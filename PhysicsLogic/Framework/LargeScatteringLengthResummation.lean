import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ReductionAndEmergence
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Large-Scattering-Length Resummation

Kaplan-Savage-Wise 1998 and Bedaque-Hammer-van Kolck 1998 independently use
the same narrow low-energy inference.  In a regime with an anomalously large
two-body scattering length, a selected leading two-body graph family must be
resummed to all orders.  A paper-local resummation calculation produces a
resummed description, and a separate paper-local recovery calculation
identifies the selected leading low-energy amplitude.

KSW realizes the route with the PDS bubble chain and a unitary S-wave
amplitude.  Bedaque-Hammer-van Kolck realize it with the dressed dibaryon
propagator and the scattering-length term of effective-range theory.  This
module does not identify the two graph families, propagators, subtraction
schemes, cutoffs, or three-body forces in its neutral route API. Its
`ElasticSWave` realization supplies the actual common reduced amplitude,
scalar S-matrix, and elastic-unitarity condition. The finite countermodel
readouts below separately test the more general selected-route API.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ReductionAndEmergence
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uSystem uMomentum uRegime uResummed uTarget uDerivation uTheory uWorld

/-! The reduced elastic S-wave amplitude common to the two original
resummation calculations. `effectiveRangeFunction` is the real quantity
`k cot(delta)`, not a claim that its low-energy expansion is exact. -/
namespace ElasticSWave

noncomputable section

def denominator (effectiveRangeFunction momentum : Real) : Complex :=
  (effectiveRangeFunction : Complex) - Complex.I * (momentum : Complex)

def reducedAmplitude (effectiveRangeFunction momentum : Real) : Complex :=
  (denominator effectiveRangeFunction momentum)⁻¹

def sMatrix (momentum : Real) (amplitude : Complex) : Complex :=
  1 + 2 * Complex.I * (momentum : Complex) * amplitude

def ElasticUnitaryAt (momentum : Real) (amplitude : Complex) : Prop :=
  Complex.normSq (sMatrix momentum amplitude) = 1

def OpticalTheoremAt (momentum : Real) (amplitude : Complex) : Prop :=
  amplitude.im = momentum * Complex.normSq amplitude

/-- The positive-momentum finite real inverse-amplitude chart. Unitarity is
derived from this formula, not supplied as a second physical restriction.
The zero amplitude is outside this chart; the contact formula includes it. -/
def NonvacuousElasticSWaveAt
    (effectiveRangeFunction momentum : Real) (amplitude : Complex) : Prop :=
  0 < momentum ∧
    amplitude = reducedAmplitude effectiveRangeFunction momentum

theorem denominator_ne_zero_of_positive_momentum
    (effectiveRangeFunction momentum : Real) (positive : 0 < momentum) :
    denominator effectiveRangeFunction momentum ≠ 0 := by
  intro zero
  have imaginary := congrArg Complex.im zero
  have : -momentum = 0 := by simpa [denominator] using imaginary
  exact (ne_of_gt positive) (neg_eq_zero.mp this)

theorem s_matrix_is_outgoing_incoming_ratio
    (effectiveRangeFunction momentum : Real)
    (nonpole : denominator effectiveRangeFunction momentum ≠ 0) :
    sMatrix momentum (reducedAmplitude effectiveRangeFunction momentum) =
      star (denominator effectiveRangeFunction momentum) /
        denominator effectiveRangeFunction momentum := by
  unfold sMatrix reducedAmplitude
  apply (eq_div_iff nonpole).2
  simp only [add_mul, one_mul, mul_assoc,
    inv_mul_cancel₀ nonpole, mul_one]
  simp [denominator]
  ring

theorem reduced_amplitude_is_elastic_unitary
    (effectiveRangeFunction momentum : Real)
    (nonpole : denominator effectiveRangeFunction momentum ≠ 0) :
    ElasticUnitaryAt momentum
      (reducedAmplitude effectiveRangeFunction momentum) := by
  rw [ElasticUnitaryAt, s_matrix_is_outgoing_incoming_ratio _ _ nonpole]
  simpa using div_self (mt Complex.normSq_eq_zero.mp nonpole)

theorem elastic_unitarity_iff_optical_theorem
    (momentum : Real) (amplitude : Complex) (positive : 0 < momentum) :
    ElasticUnitaryAt momentum amplitude ↔
      OpticalTheoremAt momentum amplitude := by
  unfold ElasticUnitaryAt OpticalTheoremAt sMatrix
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.re_ofNat, Complex.im_ofNat]
  constructor <;> intro h <;> nlinarith [sq_nonneg amplitude.re,
    sq_nonneg amplitude.im]

theorem real_effective_range_function_realizes_elastic_scattering
    (effectiveRangeFunction momentum : Real) (positive : 0 < momentum) :
    NonvacuousElasticSWaveAt effectiveRangeFunction momentum
      (reducedAmplitude effectiveRangeFunction momentum) :=
  ⟨positive, rfl⟩

theorem nonvacuous_elastic_s_wave_iff_explicit_amplitude
    (effectiveRangeFunction momentum : Real) (amplitude : Complex) :
    NonvacuousElasticSWaveAt effectiveRangeFunction momentum amplitude ↔
      0 < momentum ∧ amplitude =
        ((effectiveRangeFunction : Complex) - Complex.I * (momentum : Complex))⁻¹ :=
  Iff.rfl

/-- Exact preservation of the previous three-clause specification. -/
theorem nonvacuous_elastic_s_wave_iff_amplitude_and_unitarity
    (effectiveRangeFunction momentum : Real) (amplitude : Complex) :
    NonvacuousElasticSWaveAt effectiveRangeFunction momentum amplitude ↔
      0 < momentum ∧ amplitude = reducedAmplitude effectiveRangeFunction momentum ∧
        ElasticUnitaryAt momentum amplitude := by
  constructor
  · rintro ⟨positive, rfl⟩
    exact ⟨positive, rfl, reduced_amplitude_is_elastic_unitary _ _
      (denominator_ne_zero_of_positive_momentum _ _ positive)⟩
  · rintro ⟨positive, formula, _unitary⟩
    exact ⟨positive, formula⟩

theorem nonvacuous_elastic_s_wave_has_unitarity_and_optical_theorem
    (effectiveRangeFunction momentum : Real) (amplitude : Complex)
    (physical : NonvacuousElasticSWaveAt effectiveRangeFunction momentum amplitude) :
    ElasticUnitaryAt momentum amplitude ∧ OpticalTheoremAt momentum amplitude := by
  have unitary :=
    ((nonvacuous_elastic_s_wave_iff_amplitude_and_unitarity _ _ _).mp physical).2.2
  exact ⟨unitary, (elastic_unitarity_iff_optical_theorem _ _ physical.1).mp unitary⟩

theorem inverse_amplitude_recovers_real_effective_range_function
    (effectiveRangeFunction momentum : Real) :
    Complex.I * (momentum : Complex) +
        (reducedAmplitude effectiveRangeFunction momentum)⁻¹ =
      (effectiveRangeFunction : Complex) := by
  simp [reducedAmplitude, denominator]

/-- The denominator factors quantify the conditioning of the physical
readout. Nonzero denominators alone are not a uniform error bound. -/
theorem phase_difference_gives_exact_amplitude_distance
    (left right momentum : Real) (positive : 0 < momentum) :
    ‖reducedAmplitude left momentum - reducedAmplitude right momentum‖ =
      |left - right| / (‖denominator left momentum‖ * ‖denominator right momentum‖) := by
  have distance := dist_inv_inv₀
    (denominator_ne_zero_of_positive_momentum left momentum positive)
    (denominator_ne_zero_of_positive_momentum right momentum positive)
  have difference : denominator left momentum - denominator right momentum =
      ((left - right : Real) : Complex) := by
    simp only [denominator, Complex.ofReal_sub]
    ring
  simpa only [dist_eq_norm, difference, Complex.norm_real, Real.norm_eq_abs,
    reducedAmplitude] using distance

theorem controlled_phase_error_bounds_amplitude_error
    (left right momentum error lowerMomentum : Real)
    (lowerPositive : 0 < lowerMomentum) (inBand : lowerMomentum ≤ momentum)
    (controlled : |left - right| ≤ error) :
    ‖reducedAmplitude left momentum - reducedAmplitude right momentum‖ ≤
      error / lowerMomentum ^ 2 := by
  have positive : 0 < momentum := lt_of_lt_of_le lowerPositive inBand
  have lowerNorm (value : Real) : lowerMomentum ≤ ‖denominator value momentum‖ := by
    calc
      lowerMomentum ≤ momentum := inBand
      _ = |(denominator value momentum).im| := by
        simp [denominator, abs_of_pos positive]
      _ ≤ ‖denominator value momentum‖ := Complex.abs_im_le_norm _
  rw [phase_difference_gives_exact_amplitude_distance _ _ _ positive]
  apply div_le_div₀ (le_trans (abs_nonneg _) controlled) controlled
    (sq_pos_of_pos lowerPositive)
  simpa only [pow_two] using
    mul_le_mul (lowerNorm left) (lowerNorm right) lowerPositive.le (norm_nonneg _)

/-- The inverse of the source amplitude readout has a different conditioning
factor: small amplitude magnitudes amplify errors in k cot(delta). -/
theorem amplitude_distance_recovers_phase_distance
    (left right momentum : Real) (positive : 0 < momentum) :
    |left - right| =
      ‖reducedAmplitude left momentum - reducedAmplitude right momentum‖ /
        (‖reducedAmplitude left momentum‖ * ‖reducedAmplitude right momentum‖) := by
  have distance := dist_inv_inv₀
    (inv_ne_zero (denominator_ne_zero_of_positive_momentum left momentum positive))
    (inv_ne_zero (denominator_ne_zero_of_positive_momentum right momentum positive))
  have difference : (reducedAmplitude left momentum)⁻¹ -
      (reducedAmplitude right momentum)⁻¹ = ((left - right : Real) : Complex) := by
    simp only [reducedAmplitude, inv_inv, denominator, Complex.ofReal_sub]
    ring
  change ‖(reducedAmplitude left momentum)⁻¹ - (reducedAmplitude right momentum)⁻¹‖ = _ at distance
  simpa only [difference, Complex.norm_real, Real.norm_eq_abs, dist_eq_norm] using distance

theorem controlled_amplitude_error_bounds_phase_error
    (left right momentum error lowerAmplitude : Real) (positive : 0 < momentum)
    (lowerPositive : 0 < lowerAmplitude)
    (leftBound : lowerAmplitude ≤ ‖reducedAmplitude left momentum‖)
    (rightBound : lowerAmplitude ≤ ‖reducedAmplitude right momentum‖)
    (controlled : ‖reducedAmplitude left momentum - reducedAmplitude right momentum‖ ≤ error) :
    |left - right| ≤ error / lowerAmplitude ^ 2 := by
  rw [amplitude_distance_recovers_phase_distance _ _ _ positive]
  apply div_le_div₀ (le_trans (norm_nonneg _) controlled) controlled
    (sq_pos_of_pos lowerPositive)
  simpa only [pow_two] using mul_le_mul leftBound rightBound lowerPositive.le (norm_nonneg _)

/-- Real phase functions on a selected positive-momentum band. The input
functions and their error bounds are supplied by a physical calculation;
this context does not assert the effective-range expansion or its accuracy. -/
def phaseApproximationContext :
    ApproximationContext (Real → Real) (Set Real) Real Real Real where
  predictions :=
    { observableIn := fun momentum band => momentum ∈ band
      predicts := fun phase momentum value => value = phase momentum }
  validity := { validAt := fun _ band => ∀ momentum ∈ band, 0 < momentum }
  agreesWithin := fun error left right => |left - right| ≤ error

def amplitudeApproximationContext :
    ApproximationContext (Real → Real) (Set Real) Real Complex Real :=
  phaseApproximationContext.mapValues (fun momentum phase => reducedAmplitude phase momentum)
    (fun error left right => ‖left - right‖ ≤ error)

/-- Deterministic phase readouts reduce directed prediction matching to a
uniform error on the selected available momenta, with an inhabited sector. -/
theorem controlled_phase_approximation_iff_nonempty_sector_and_uniform_error
    (approximate target : Real → Real) (band : Set Real)
    (sector : PhysicsLogic.Philosophy.Representation.ObservableSector Real) (error : Real) :
    phaseApproximationContext.ControlledApproximation approximate target band sector error ↔
      (∀ momentum ∈ band, 0 < momentum) ∧
        (∃ momentum, sector momentum ∧ momentum ∈ band) ∧
          ∀ momentum, sector momentum → momentum ∈ band →
            |approximate momentum - target momentum| ≤ error := by
  rw [controlled_approximation_iff_explicit_prediction_matches]
  simp only [phaseApproximationContext, exists_eq_left, forall_eq, and_self_left]
  constructor
  · rintro ⟨valid, ⟨momentum, _value, selected, inside, _predicted⟩, bound⟩
    exact ⟨valid, ⟨momentum, selected, inside⟩, bound⟩
  · rintro ⟨valid, ⟨momentum, selected, inside⟩, bound⟩
    exact ⟨valid, ⟨momentum, target momentum, selected, inside, rfl⟩, bound⟩

/-- The same physical momentum domain survives the readout map. An exact
algebraic inverse does not remove the norm-error condition on the right. -/
theorem controlled_amplitude_approximation_iff_nonempty_sector_and_uniform_error
    (approximate target : Real → Real) (band : Set Real)
    (sector : PhysicsLogic.Philosophy.Representation.ObservableSector Real) (error : Real) :
    amplitudeApproximationContext.ControlledApproximation approximate target band sector error ↔
      (∀ momentum ∈ band, 0 < momentum) ∧
        (∃ momentum, sector momentum ∧ momentum ∈ band) ∧
          ∀ momentum, sector momentum → momentum ∈ band →
            ‖reducedAmplitude (approximate momentum) momentum -
              reducedAmplitude (target momentum) momentum‖ ≤ error := by
  rw [controlled_approximation_iff_explicit_prediction_matches]
  simp only [amplitudeApproximationContext, ApproximationContext.mapValues,
    PhysicsLogic.Philosophy.Representation.PredictionContext.mapValues,
    phaseApproximationContext, exists_eq_left, forall_eq, and_self_left]
  constructor
  · rintro ⟨valid, ⟨momentum, _value, selected, inside, _predicted⟩, bound⟩
    exact ⟨valid, ⟨momentum, selected, inside⟩, bound⟩
  · rintro ⟨valid, ⟨momentum, selected, inside⟩, bound⟩
    exact ⟨valid, ⟨momentum, reducedAmplitude (target momentum) momentum,
      selected, inside, rfl⟩, bound⟩

theorem controlled_phase_approximation_transfers_to_the_amplitude
    (approximate target : Real → Real) (band : Set Real)
    (sector : PhysicsLogic.Philosophy.Representation.ObservableSector Real)
    (error lowerMomentum : Real)
    (controlled : phaseApproximationContext.ControlledApproximation
      approximate target band sector error)
    (lowerPositive : 0 < lowerMomentum)
    (inBand : ∀ momentum, sector momentum → momentum ∈ band → lowerMomentum ≤ momentum) :
    amplitudeApproximationContext.ControlledApproximation
      approximate target band sector (error / lowerMomentum ^ 2) := by
  apply controlled_approximation_transfers_through_a_stable_readout
    phaseApproximationContext _ _ _ _ _ _ _ _ controlled
  intro momentum selected applicable left right agreement
  exact controlled_phase_error_bounds_amplitude_error _ _ _ _ _
    lowerPositive (inBand momentum selected applicable) agreement

/-- Exact invertibility becomes controlled inverse reconstruction only with
uniform conditioning on the actual predicted amplitudes in the active sector.
This does not require a global lower bound on every possible amplitude. -/
theorem controlled_amplitude_approximation_recovers_the_phase
    (approximate target : Real → Real) (band : Set Real)
    (sector : PhysicsLogic.Philosophy.Representation.ObservableSector Real)
    (error lowerAmplitude : Real)
    (controlled : amplitudeApproximationContext.ControlledApproximation
      approximate target band sector error)
    (lowerPositive : 0 < lowerAmplitude)
    (conditioned : ∀ momentum, sector momentum → momentum ∈ band →
      lowerAmplitude ≤ ‖reducedAmplitude (approximate momentum) momentum‖ ∧
        lowerAmplitude ≤ ‖reducedAmplitude (target momentum) momentum‖) :
    phaseApproximationContext.ControlledApproximation
      approximate target band sector (error / lowerAmplitude ^ 2) := by
  rw [controlled_amplitude_approximation_iff_nonempty_sector_and_uniform_error] at controlled
  rw [controlled_phase_approximation_iff_nonempty_sector_and_uniform_error]
  refine ⟨controlled.1, controlled.2.1, ?_⟩
  intro momentum selected inside
  exact controlled_amplitude_error_bounds_phase_error _ _ _ _ _ (controlled.1 momentum inside)
    lowerPositive (conditioned momentum selected inside).1 (conditioned momentum selected inside).2
    (controlled.2.2 momentum selected inside)

theorem two_phase_approximations_give_a_combined_amplitude_error
    (approximate intermediate target : Real → Real) (band : Set Real)
    (sector : PhysicsLogic.Philosophy.Representation.ObservableSector Real)
    (firstError secondError lowerMomentum : Real)
    (first : phaseApproximationContext.ControlledApproximation
      approximate intermediate band sector firstError)
    (second : phaseApproximationContext.ControlledApproximation
      intermediate target band sector secondError)
    (lowerPositive : 0 < lowerMomentum)
    (inBand : ∀ momentum, sector momentum → momentum ∈ band → lowerMomentum ≤ momentum) :
    amplitudeApproximationContext.ControlledApproximation
      approximate target band sector ((firstError + secondError) / lowerMomentum ^ 2) := by
  apply controlled_phase_approximation_transfers_to_the_amplitude
    _ _ _ _ _ _ ?_ lowerPositive inBand
  apply controlled_approximations_compose_with_an_explicit_accuracy_rule
    phaseApproximationContext _ _ _ _ _ _ _ _ first second
  intro left middle right firstBound secondBound
  exact (abs_sub_le left middle right).trans (add_le_add firstBound secondBound)

theorem controlled_phase_approximation_contains_actual_elastic_scattering
    (approximate target : Real → Real) (band : Set Real)
    (sector : PhysicsLogic.Philosophy.Representation.ObservableSector Real) (error : Real)
    (controlled : phaseApproximationContext.ControlledApproximation
      approximate target band sector error) :
    ∃ momentum, sector momentum ∧ momentum ∈ band ∧
      NonvacuousElasticSWaveAt (approximate momentum) momentum
        (reducedAmplitude (approximate momentum) momentum) ∧
      NonvacuousElasticSWaveAt (target momentum) momentum
        (reducedAmplitude (target momentum) momentum) := by
  obtain ⟨momentum, _value, selected, applicable, _prediction⟩ := controlled.2.2.1
  have positive := controlled.1 momentum applicable
  exact ⟨momentum, selected, applicable,
    real_effective_range_function_realizes_elastic_scattering _ _ positive,
    real_effective_range_function_realizes_elastic_scattering _ _ positive⟩

/-- The interference term in the elastic optical theorem, at first order
in an amplitude correction. It is not exact unitarity of their sum. -/
def LinearizedOpticalTheoremAt
    (momentum : Real) (leading correction : Complex) : Prop :=
  correction.im = 2 * momentum * (star leading * correction).re

def opticalDefect (momentum : Real) (amplitude : Complex) : Real :=
  amplitude.im - momentum * Complex.normSq amplitude

/-- The first-order response to a real change of k cot(delta). -/
def inverseRangeCorrection (variation : Real) (leading : Complex) : Complex :=
  -(variation : Complex) * leading ^ 2

theorem real_inverse_range_correction_satisfies_linearized_unitarity
    (momentum variation : Real) (leading : Complex)
    (leadingOptical : OpticalTheoremAt momentum leading) :
    LinearizedOpticalTheoremAt momentum leading
      (inverseRangeCorrection variation leading) := by
  simp only [OpticalTheoremAt, Complex.normSq_apply] at leadingOptical
  simp only [LinearizedOpticalTheoremAt, inverseRangeCorrection, pow_two,
    Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im,
    show (star leading).re = leading.re from rfl,
    show (star leading).im = -leading.im from rfl,
    zero_mul, add_zero, sub_zero, neg_mul]
  linear_combination (-2 * variation * leading.re) * leadingOptical

/-- The exact remainder of a single real inverse-amplitude insertion. The
identity does not assert that the remainder is small at arbitrary momentum. -/
theorem real_inverse_range_shift_has_exact_quadratic_remainder
    (effectiveRangeFunction variation momentum : Real)
    (initialNonpole : denominator effectiveRangeFunction momentum ≠ 0)
    (shiftedNonpole : denominator (effectiveRangeFunction + variation) momentum ≠ 0) :
    reducedAmplitude (effectiveRangeFunction + variation) momentum =
      reducedAmplitude effectiveRangeFunction momentum +
        inverseRangeCorrection variation (reducedAmplitude effectiveRangeFunction momentum) +
          (variation : Complex) ^ 2 * (reducedAmplitude effectiveRangeFunction momentum) ^ 2 *
            reducedAmplitude (effectiveRangeFunction + variation) momentum := by
  unfold reducedAmplitude inverseRangeCorrection
  field_simp
  simp only [denominator, Complex.ofReal_add]
  ring

/-- Real inverse-amplitude data keep the outgoing imaginary denominator at
least the positive momentum, including at infinite scattering length. -/
theorem positive_momentum_bounds_reduced_amplitude
    (effectiveRangeFunction momentum : Real) (positive : 0 < momentum) :
    ‖reducedAmplitude effectiveRangeFunction momentum‖ ≤ momentum⁻¹ := by
  have lower : momentum ≤ ‖denominator effectiveRangeFunction momentum‖ := by
    calc
      momentum = |(denominator effectiveRangeFunction momentum).im| := by
        simp [denominator, abs_of_pos positive]
      _ ≤ ‖denominator effectiveRangeFunction momentum‖ := Complex.abs_im_le_norm _
  simpa only [reducedAmplitude, norm_inv] using inv_anti₀ positive lower

theorem real_inverse_range_insertion_has_relative_bound
    (effectiveRangeFunction variation momentum : Real) (positive : 0 < momentum) :
    ‖inverseRangeCorrection variation (reducedAmplitude effectiveRangeFunction momentum)‖ ≤
      (|variation| / momentum) * ‖reducedAmplitude effectiveRangeFunction momentum‖ := by
  have bounded := positive_momentum_bounds_reduced_amplitude effectiveRangeFunction momentum positive
  rw [inverseRangeCorrection, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ = (|variation| * ‖reducedAmplitude effectiveRangeFunction momentum‖) *
        ‖reducedAmplitude effectiveRangeFunction momentum‖ := by ring
    _ ≤ (|variation| * momentum⁻¹) * ‖reducedAmplitude effectiveRangeFunction momentum‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bounded (abs_nonneg _)) (norm_nonneg _)
    _ = _ := by ring

/-- A bound for the selected real shift, not for unknown higher terms in the
physical effective-range function. No small-shift assumption is hidden here. -/
theorem real_inverse_range_shift_has_relative_quadratic_error
    (effectiveRangeFunction variation momentum : Real) (positive : 0 < momentum) :
    ‖reducedAmplitude (effectiveRangeFunction + variation) momentum -
      (reducedAmplitude effectiveRangeFunction momentum +
        inverseRangeCorrection variation (reducedAmplitude effectiveRangeFunction momentum))‖ ≤
      (|variation| / momentum) ^ 2 * ‖reducedAmplitude effectiveRangeFunction momentum‖ := by
  have remainder : reducedAmplitude (effectiveRangeFunction + variation) momentum -
      (reducedAmplitude effectiveRangeFunction momentum +
        inverseRangeCorrection variation (reducedAmplitude effectiveRangeFunction momentum)) =
      (variation : Complex) ^ 2 * (reducedAmplitude effectiveRangeFunction momentum) ^ 2 *
        reducedAmplitude (effectiveRangeFunction + variation) momentum := by
    linear_combination real_inverse_range_shift_has_exact_quadratic_remainder
      effectiveRangeFunction variation momentum
      (denominator_ne_zero_of_positive_momentum _ _ positive)
      (denominator_ne_zero_of_positive_momentum _ _ positive)
  rw [remainder, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ = (|variation| ^ 2 * ‖reducedAmplitude effectiveRangeFunction momentum‖) *
        (‖reducedAmplitude effectiveRangeFunction momentum‖ *
          ‖reducedAmplitude (effectiveRangeFunction + variation) momentum‖) := by ring
    _ ≤ (|variation| ^ 2 * ‖reducedAmplitude effectiveRangeFunction momentum‖) *
        (momentum⁻¹ * momentum⁻¹) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (positive_momentum_bounds_reduced_amplitude _ _ positive)
          (positive_momentum_bounds_reduced_amplitude _ _ positive)
          (norm_nonneg _) (inv_nonneg.mpr positive.le))
        (mul_nonneg (sq_nonneg _) (norm_nonneg _))
    _ = _ := by ring

theorem first_order_truncation_has_quadratic_optical_defect
    (momentum parameter : Real) (leading correction : Complex)
    (leadingOptical : OpticalTheoremAt momentum leading)
    (linearized : LinearizedOpticalTheoremAt momentum leading correction) :
    opticalDefect momentum (leading + (parameter : Complex) * correction) =
      -momentum * parameter ^ 2 * Complex.normSq correction := by
  simp only [OpticalTheoremAt, Complex.normSq_apply] at leadingOptical
  simp only [LinearizedOpticalTheoremAt, Complex.mul_re,
    show (star leading).re = leading.re from rfl,
    show (star leading).im = -leading.im from rfl,
    neg_mul, sub_neg_eq_add] at linearized
  simp only [opticalDefect, Complex.add_im, Complex.add_re,
    Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
    Complex.normSq_apply, zero_mul, add_zero, sub_zero]
  linear_combination leadingOptical + parameter * linearized

theorem nonzero_first_order_truncation_is_not_exactly_unitary
    (momentum parameter : Real) (leading correction : Complex)
    (positive : 0 < momentum) (nonzeroParameter : parameter ≠ 0)
    (nonzeroCorrection : correction ≠ 0)
    (leadingOptical : OpticalTheoremAt momentum leading)
    (linearized : LinearizedOpticalTheoremAt momentum leading correction) :
    ¬ElasticUnitaryAt momentum (leading + (parameter : Complex) * correction) := by
  intro unitary
  have optical := (elastic_unitarity_iff_optical_theorem _ _ positive).mp unitary
  have defect := first_order_truncation_has_quadratic_optical_defect
    momentum parameter leading correction leadingOptical linearized
  have zero : opticalDefect momentum (leading + (parameter : Complex) * correction) = 0 :=
    sub_eq_zero.mpr optical
  have normPositive : 0 < Complex.normSq correction :=
    (Complex.normSq_pos).mpr nonzeroCorrection
  have productPositive : 0 < momentum * parameter ^ 2 * Complex.normSq correction :=
    mul_pos (mul_pos positive (sq_pos_of_ne_zero nonzeroParameter)) normPositive
  rw [zero] at defect
  nlinarith

/-- A real contact coefficient in a subtraction scheme can vanish. Its
amplitude therefore has a separate nonsingular formula instead of forcing
the inverse-amplitude parameterization through a zero of the amplitude. -/
def contactDenominator (coupling subtractionScale momentum : Real) : Complex :=
  1 + (coupling : Complex) *
    ((subtractionScale : Complex) + Complex.I * (momentum : Complex))

def contactAmplitude (coupling subtractionScale momentum : Real) : Complex :=
  -(coupling : Complex) / contactDenominator coupling subtractionScale momentum

theorem contact_denominator_ne_zero_of_positive_momentum
    (coupling subtractionScale momentum : Real) (positive : 0 < momentum) :
    contactDenominator coupling subtractionScale momentum ≠ 0 := by
  intro zero
  have imaginary := congrArg Complex.im zero
  have product : coupling * momentum = 0 := by simpa [contactDenominator] using imaginary
  have vanishing := (mul_eq_zero.mp product).resolve_right (ne_of_gt positive)
  subst coupling
  simp [contactDenominator] at zero

theorem contact_s_matrix_is_outgoing_incoming_ratio
    (coupling subtractionScale momentum : Real)
    (nonpole : contactDenominator coupling subtractionScale momentum ≠ 0) :
    sMatrix momentum (contactAmplitude coupling subtractionScale momentum) =
      star (contactDenominator coupling subtractionScale momentum) /
        contactDenominator coupling subtractionScale momentum := by
  unfold sMatrix contactAmplitude
  apply (eq_div_iff nonpole).2
  field_simp
  simp [contactDenominator]
  ring

theorem real_contact_amplitude_is_elastic_unitary
    (coupling subtractionScale momentum : Real)
    (nonpole : contactDenominator coupling subtractionScale momentum ≠ 0) :
    ElasticUnitaryAt momentum
      (contactAmplitude coupling subtractionScale momentum) := by
  rw [ElasticUnitaryAt,
    contact_s_matrix_is_outgoing_incoming_ratio _ _ _ nonpole]
  simpa using div_self (mt Complex.normSq_eq_zero.mp nonpole)

theorem nonzero_contact_recovers_effective_range_function
    (coupling subtractionScale momentum : Real) (nonzero : coupling ≠ 0) :
    contactAmplitude coupling subtractionScale momentum =
      reducedAmplitude (-coupling⁻¹ - subtractionScale) momentum := by
  have complexNonzero : (coupling : Complex) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr nonzero
  unfold contactAmplitude contactDenominator reducedAmplitude denominator
  push_cast
  field_simp
  simp only [one_div]
  rw [← inv_neg]
  congr 1
  ring

/-- One derivative contact, dressed on both sides by the leading bubble
chain. The coefficient includes its selected powers of external momentum. -/
def contactInsertionAmplitude
    (coupling insertion subtractionScale momentum : Real) : Complex :=
  -(insertion : Complex) / contactDenominator coupling subtractionScale momentum ^ 2

/-- Resumming the inserted contact adds a specific quadratic remainder.
This exact identity does not promote that resummation to a justified EFT
approximation; the source may retain the insertion only to first order. -/
theorem contact_shift_has_exact_quadratic_remainder
    (coupling insertion subtractionScale momentum : Real)
    (initialNonpole : contactDenominator coupling subtractionScale momentum ≠ 0)
    (shiftedNonpole : contactDenominator (coupling + insertion) subtractionScale momentum ≠ 0) :
    contactAmplitude (coupling + insertion) subtractionScale momentum =
      contactAmplitude coupling subtractionScale momentum +
        contactInsertionAmplitude coupling insertion subtractionScale momentum +
          (insertion : Complex) ^ 2 *
            ((subtractionScale : Complex) + Complex.I * (momentum : Complex)) /
            (contactDenominator coupling subtractionScale momentum ^ 2 *
              contactDenominator (coupling + insertion) subtractionScale momentum) := by
  unfold contactAmplitude contactInsertionAmplitude
  field_simp
  simp only [contactDenominator, Complex.ofReal_add]
  ring

theorem contact_insertion_is_real_inverse_range_correction
    (coupling insertion subtractionScale momentum : Real) (nonzero : coupling ≠ 0) :
    contactInsertionAmplitude coupling insertion subtractionScale momentum =
      inverseRangeCorrection (insertion / coupling ^ 2)
        (contactAmplitude coupling subtractionScale momentum) := by
  have complexNonzero : (coupling : Complex) ≠ 0 := Complex.ofReal_ne_zero.mpr nonzero
  unfold contactInsertionAmplitude inverseRangeCorrection contactAmplitude
  push_cast
  field_simp

/-- The first two effective-range matching equations determine both reduced
amplitude terms. The subtraction scale drops out of each term separately.
The contact formulas encode the evaluated leading sum and single insertion;
this theorem does not assert convergence of a series of diagrams. -/
theorem matched_contacts_recover_the_two_effective_range_terms
    (coupling derivative inverseLength rangeCoefficient subtractionScale momentum : Real)
    (leadingMatching : (inverseLength - subtractionScale) * coupling = 1)
    (derivativeMatching :
      (inverseLength - subtractionScale) * derivative = rangeCoefficient * coupling) :
    contactAmplitude coupling subtractionScale momentum =
        reducedAmplitude (-inverseLength) momentum /\
      contactInsertionAmplitude coupling (derivative * momentum ^ 2) subtractionScale momentum =
        inverseRangeCorrection (rangeCoefficient * momentum ^ 2)
          (reducedAmplitude (-inverseLength) momentum) := by
  have nonzero : coupling ≠ 0 := by
    intro zero
    simp [zero] at leadingMatching
  have inverse : coupling⁻¹ = inverseLength - subtractionScale := by
    apply (mul_right_cancel₀ nonzero)
    simpa [nonzero] using leadingMatching.symm
  have coefficient : derivative = rangeCoefficient * coupling ^ 2 := by
    calc
      derivative = coupling * ((inverseLength - subtractionScale) * derivative) := by
        rw [← mul_assoc, mul_comm coupling, leadingMatching, one_mul]
      _ = _ := by rw [derivativeMatching]; ring
  have leading : contactAmplitude coupling subtractionScale momentum =
      reducedAmplitude (-inverseLength) momentum := by
    rw [nonzero_contact_recovers_effective_range_function _ _ _ nonzero, inverse]
    congr 1
    ring
  refine ⟨leading, ?_⟩
  rw [contact_insertion_is_real_inverse_range_correction _ _ _ _ nonzero, leading]
  congr 1
  rw [coefficient]
  field_simp

/-- A natural effective-range coefficient controls the single dressed
insertion relative to the leading amplitude at every positive momentum.
Smallness requires bound * momentum / cutoff < 1; higher shape coefficients
and the physical truncation remainder are not controlled by this result. -/
theorem matched_contacts_bound_the_relative_range_insertion
    (coupling derivative inverseLength rangeCoefficient subtractionScale momentum cutoff bound : Real)
    (positive : 0 < momentum) (cutoffPositive : 0 < cutoff)
    (leadingMatching : (inverseLength - subtractionScale) * coupling = 1)
    (derivativeMatching :
      (inverseLength - subtractionScale) * derivative = rangeCoefficient * coupling)
    (naturalRange : |cutoff * rangeCoefficient| <= bound) :
    ‖contactInsertionAmplitude coupling (derivative * momentum ^ 2) subtractionScale momentum‖ <=
      (bound * momentum / cutoff) * ‖contactAmplitude coupling subtractionScale momentum‖ := by
  obtain ⟨leading, insertion⟩ := matched_contacts_recover_the_two_effective_range_terms
    coupling derivative inverseLength rangeCoefficient subtractionScale momentum
    leadingMatching derivativeMatching
  rw [leading, insertion]
  apply (real_inverse_range_insertion_has_relative_bound _ _ _ positive).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have rangeBound : |rangeCoefficient| <= bound / cutoff := by
    apply (le_div_iff₀ cutoffPositive).2
    simpa [abs_mul, abs_of_pos cutoffPositive, mul_comm] using naturalRange
  calc
    |rangeCoefficient * momentum ^ 2| / momentum = |rangeCoefficient| * momentum := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg momentum)]
      field_simp
    _ <= (bound / cutoff) * momentum := mul_le_mul_of_nonneg_right rangeBound positive.le
    _ = _ := by ring

theorem real_contact_insertion_satisfies_linearized_unitarity
    (coupling insertion subtractionScale momentum : Real)
    (positive : 0 < momentum)
    (nonpole : contactDenominator coupling subtractionScale momentum ≠ 0) :
    LinearizedOpticalTheoremAt momentum
      (contactAmplitude coupling subtractionScale momentum)
      (contactInsertionAmplitude coupling insertion subtractionScale momentum) := by
  by_cases nonzero : coupling = 0
  · subst coupling
    simp [LinearizedOpticalTheoremAt, contactAmplitude,
      contactInsertionAmplitude, contactDenominator]
  · rw [contact_insertion_is_real_inverse_range_correction _ _ _ _ nonzero]
    apply real_inverse_range_correction_satisfies_linearized_unitarity
    exact (elastic_unitarity_iff_optical_theorem _ _ positive).mp
      (real_contact_amplitude_is_elastic_unitary _ _ _ nonpole)

namespace Countermodels

theorem outgoing_unitarity_limit_is_nonvacuous :
    NonvacuousElasticSWaveAt 0 1 Complex.I := by
  convert real_effective_range_function_realizes_elastic_scattering 0 1
    (by norm_num) using 1
  norm_num [reducedAmplitude, denominator, Complex.inv_def,
    Complex.normSq_apply, Complex.ext_iff]

theorem incoming_branch_violates_elastic_unitarity :
    reducedAmplitude 0 (-1) = -Complex.I ∧
      ¬ElasticUnitaryAt 1 (reducedAmplitude 0 (-1)) := by
  norm_num [reducedAmplitude, denominator, ElasticUnitaryAt, sMatrix,
    Complex.inv_def, Complex.normSq_apply, Complex.ext_iff]

end Countermodels

end

end ElasticSWave

/-- The selected large-length two-body description before target recovery. -/
structure LargeLengthResummationSourceDescription
    (System : Type uSystem)
    (Momentum : Type uMomentum)
    (Regime : Type uRegime)
    (ResummedDescription : Type uResummed) where
  system : System
  momentum : Momentum
  regime : Regime
  resummedDescription : ResummedDescription

/-- The selected low-energy description recovered by the resummation. -/
structure LargeLengthLowEnergyDescription
    (System : Type uSystem)
    (Momentum : Type uMomentum)
    (Regime : Type uRegime)
    (LowEnergyTarget : Type uTarget) where
  system : System
  momentum : Momentum
  regime : Regime
  lowEnergyTarget : LowEnergyTarget

/-- The resummed object together with the low-energy behavior it recovers. -/
structure ResummedLowEnergyBehavior
    (ResummedDescription : Type uResummed)
    (LowEnergyTarget : Type uTarget) where
  resummedDescription : ResummedDescription
  lowEnergyTarget : LowEnergyTarget

/--
Proof-free semantics selected by one large-scattering-length resummation
argument. Besides the five selected physical objects, the model retains every
relation family used by the shared route. It stores no proof that the regime
is controlled, resummation is required, or the target amplitude is recovered.
-/
structure LargeScatteringLengthResummationCalculationModel
    (System : Type uSystem)
    (Momentum : Type uMomentum)
    (Regime : Type uRegime)
    (ResummedDescription : Type uResummed)
    (LowEnergyTarget : Type uTarget) where
  system : System
  momentum : Momentum
  regime : Regime
  resummedDescription : ResummedDescription
  lowEnergyTarget : LowEnergyTarget
  validAt : (System × Momentum) → Regime → Prop
  largeTwoBodyScatteringLengthAt : System → Regime → Prop
  allOrderTwoBodyResummationRequiredAt :
    ResummedDescription → System → Momentum → Regime → Prop
  resummedDescriptionObtainedAt :
    ResummedDescription → System → Momentum → Regime → Prop
  lowEnergyTargetRecoveredByAt :
    LowEnergyTarget →
      ResummedDescription → System → Momentum → Regime → Prop

/--
Proof-free provenance source for one paper-local large-length resummation
derivation. It stores the exact model and a typed derivation token, but no
proof that the token obtains and no resummation or recovery output.
-/
structure LargeLengthResummationDerivationSourceDescription
    (System : Type uSystem)
    (Momentum : Type uMomentum)
    (Regime : Type uRegime)
    (ResummedDescription : Type uResummed)
    (LowEnergyTarget : Type uTarget)
    (Derivation : Type uDerivation) where
  model :
    LargeScatteringLengthResummationCalculationModel
      System Momentum Regime ResummedDescription LowEnergyTarget
  sourceDerivation : Derivation

/--
Source-sensitive structural-explanation constraint for one selected
large-length resummation. It keeps the proof-free physical source
description, one typed paper derivation, and its proposition-valued
realization relation, but no resummation or recovery output.
-/
structure LargeLengthResummationExplanationSourceConstraint
    (System : Type uSystem)
    (Momentum : Type uMomentum)
    (Regime : Type uRegime)
    (ResummedDescription : Type uResummed)
    (Derivation : Type uDerivation) where
  resummationSource :
    LargeLengthResummationSourceDescription
      System Momentum Regime ResummedDescription
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

namespace LargeScatteringLengthResummationCalculationModel

variable
  {System : Type uSystem}
  {Momentum : Type uMomentum}
  {Regime : Type uRegime}
  {ResummedDescription : Type uResummed}
  {LowEnergyTarget : Type uTarget}

/--
The actual selected large-length setup at one proof-free model. This is
model-native rather than implication-valued: validity and the anomalously
large two-body length both hold at the model's own selected data.
-/
def LargeLengthSetup
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget) : Prop :=
  model.validAt (model.system, model.momentum) model.regime ∧
    model.largeTwoBodyScatteringLengthAt model.system model.regime

/--
The complete realized large-scattering-length resummation result at one
proof-free model.

This direct proposition is stronger than the implication-valued calculation
contracts: the selected system-momentum pair is actually valid in the
selected large-length regime, all-order resummation is actually required for
the selected description, that description is actually obtained, and it
actually recovers the selected low-energy target.
-/
def NonvacuousLargeScatteringLengthResummationAt
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget) : Prop :=
  model.LargeLengthSetup ∧
    model.allOrderTwoBodyResummationRequiredAt
        model.resummedDescription model.system model.momentum model.regime ∧
      model.resummedDescriptionObtainedAt
          model.resummedDescription model.system model.momentum model.regime ∧
        model.lowEnergyTargetRecoveredByAt
          model.lowEnergyTarget model.resummedDescription model.system
            model.momentum model.regime

/-- The exact source-side description selected by this resummation model. -/
def selectedLargeLengthResummationSourceDescription
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget) :
    LargeLengthResummationSourceDescription
      System Momentum Regime ResummedDescription where
  system := model.system
  momentum := model.momentum
  regime := model.regime
  resummedDescription := model.resummedDescription

/-- The exact reduced low-energy description selected by this model. -/
def selectedLargeLengthLowEnergyDescription
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget) :
    LargeLengthLowEnergyDescription
      System Momentum Regime LowEnergyTarget where
  system := model.system
  momentum := model.momentum
  regime := model.regime
  lowEnergyTarget := model.lowEnergyTarget

/-- The resummed behavior whose recovery is established by the route. -/
def selectedResummedLowEnergyBehavior
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget) :
    ResummedLowEnergyBehavior ResummedDescription LowEnergyTarget where
  resummedDescription := model.resummedDescription
  lowEnergyTarget := model.lowEnergyTarget

/-- Exact selected model and typed paper-local derivation. -/
def selectedLargeLengthResummationDerivationSourceDescription
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation) :
    LargeLengthResummationDerivationSourceDescription
      System Momentum Regime ResummedDescription LowEnergyTarget Derivation where
  model := model
  sourceDerivation := sourceDerivation

/-- Source-sensitive structural constraint selected by this model. -/
def selectedLargeLengthResummationExplanationSourceConstraint
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    LargeLengthResummationExplanationSourceConstraint
      System Momentum Regime ResummedDescription Derivation where
  resummationSource :=
    model.selectedLargeLengthResummationSourceDescription
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-!
The realization relation retains the inhabited anomalous-length setup and the
actual all-orders requirement. Source support is the obtained resummed
description. The reduced description exhibits the behavior only when that
description actually recovers the selected low-energy target.
-/
def toDerivationalReductionContext
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget) :
    RealizationContext
      (LargeLengthResummationSourceDescription
        System Momentum Regime ResummedDescription)
      (LargeLengthLowEnergyDescription
        System Momentum Regime LowEnergyTarget)
      (ResummedLowEnergyBehavior ResummedDescription LowEnergyTarget) where
  realizes := fun source reduced =>
    source = model.selectedLargeLengthResummationSourceDescription ∧
      reduced = model.selectedLargeLengthLowEnergyDescription ∧
        model.LargeLengthSetup ∧
          model.allOrderTwoBodyResummationRequiredAt
            model.resummedDescription model.system model.momentum model.regime
  microSupports := fun source behavior =>
    source = model.selectedLargeLengthResummationSourceDescription ∧
      behavior = model.selectedResummedLowEnergyBehavior ∧
        model.resummedDescriptionObtainedAt
          model.resummedDescription model.system model.momentum model.regime
  macroExhibits := fun reduced behavior =>
    reduced = model.selectedLargeLengthLowEnergyDescription ∧
      behavior = model.selectedResummedLowEnergyBehavior ∧
        model.lowEnergyTargetRecoveredByAt
          model.lowEnergyTarget model.resummedDescription model.system
            model.momentum model.regime

/--
The selected derivational reduction uses the same physical specification as
the nonvacuous resummation result. The equivalence below reconstructs the
universal bridge, actual realization, support, and recovered behavior; they
are not separately maintained physical conditions.
-/
def DirectLargeLengthResummationDerivationalReductionAt
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget) : Prop :=
  model.NonvacuousLargeScatteringLengthResummationAt

/-- Exact equivalence to the former full realization contract. This uses the
selected-model restrictions of this adapter, not a claim that arbitrary
derivational reductions reduce to one observed result. -/
theorem direct_reduction_iff_full_realization
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget) :
  model.DirectLargeLengthResummationDerivationalReductionAt ↔
  (model.toDerivationalReductionContext.DerivationBridge ∧
    model.toDerivationalReductionContext.realizes
        model.selectedLargeLengthResummationSourceDescription
          model.selectedLargeLengthLowEnergyDescription ∧
      model.toDerivationalReductionContext.microSupports
          model.selectedLargeLengthResummationSourceDescription
            model.selectedResummedLowEnergyBehavior ∧
        model.toDerivationalReductionContext.macroExhibits
          model.selectedLargeLengthLowEnergyDescription
            model.selectedResummedLowEnergyBehavior) := by
  constructor
  · rintro ⟨setup, required, obtained, recovered⟩
    refine ⟨?_, ⟨rfl, rfl, setup, required⟩,
      ⟨rfl, rfl, obtained⟩, ⟨rfl, rfl, recovered⟩⟩
    intro source reduced behavior realizes supports
    rcases realizes with ⟨rfl, rfl, _setup, _required⟩
    rcases supports with ⟨_source, rfl, _obtained⟩
    exact ⟨rfl, rfl, recovered⟩
  · rintro ⟨_bridge, realizes, supports, exhibits⟩
    exact ⟨realizes.2.2.1, realizes.2.2.2, supports.2.2, exhibits.2.2⟩

/-!
The provenance-sensitive projection keeps the ordinary reduced description
and resummed behavior but replaces the physical source description by the
exact model plus one typed paper derivation. Realization still requires the
inhabited large-length setup and actual all-orders requirement. Source support
adds realization of the paper derivation to the actually obtained resummed
description. No established endpoint is stored.
-/
def toSourceSensitiveDerivationalReductionContext
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    RealizationContext
      (LargeLengthResummationDerivationSourceDescription
        System Momentum Regime ResummedDescription LowEnergyTarget Derivation)
      (LargeLengthLowEnergyDescription
        System Momentum Regime LowEnergyTarget)
      (ResummedLowEnergyBehavior ResummedDescription LowEnergyTarget) where
  realizes := fun source reduced =>
    source =
        model.selectedLargeLengthResummationDerivationSourceDescription
          sourceDerivation ∧
      reduced = model.selectedLargeLengthLowEnergyDescription ∧
        model.LargeLengthSetup ∧
          model.allOrderTwoBodyResummationRequiredAt
            model.resummedDescription model.system model.momentum model.regime
  microSupports := fun source behavior =>
    source =
        model.selectedLargeLengthResummationDerivationSourceDescription
          sourceDerivation ∧
      behavior = model.selectedResummedLowEnergyBehavior ∧
        derivationObtains sourceDerivation ∧
          model.resummedDescriptionObtainedAt
            model.resummedDescription model.system model.momentum model.regime
  macroExhibits := fun reduced behavior =>
    reduced = model.selectedLargeLengthLowEnergyDescription ∧
      behavior = model.selectedResummedLowEnergyBehavior ∧
        model.lowEnergyTargetRecoveredByAt
          model.lowEnergyTarget model.resummedDescription model.system
            model.momentum model.regime

/-- Source-sensitive reduction adds realization of the selected derivation
to the shared physical result, without duplicating the realization adapter. -/
def DirectSourceLargeLengthResummationDerivationalReductionAt
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  derivationObtains sourceDerivation ∧ model.NonvacuousLargeScatteringLengthResummationAt

/-- The compact source-sensitive contract retains every former realization
clause, including the named derivation and the universally quantified bridge. -/
theorem source_reduction_iff_full_realization
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
  model.DirectSourceLargeLengthResummationDerivationalReductionAt
      sourceDerivation derivationObtains ↔
  (let sourceContext :=
    model.toSourceSensitiveDerivationalReductionContext
      sourceDerivation derivationObtains
  sourceContext.DerivationBridge ∧
    sourceContext.realizes
        (model.selectedLargeLengthResummationDerivationSourceDescription
          sourceDerivation)
        model.selectedLargeLengthLowEnergyDescription ∧
      sourceContext.microSupports
          (model.selectedLargeLengthResummationDerivationSourceDescription
            sourceDerivation)
          model.selectedResummedLowEnergyBehavior ∧
      sourceContext.macroExhibits
          model.selectedLargeLengthLowEnergyDescription
            model.selectedResummedLowEnergyBehavior) := by
  constructor
  · rintro ⟨sourceRealized, setup, required, obtained, recovered⟩
    refine ⟨?_, ⟨rfl, rfl, setup, required⟩,
      ⟨rfl, rfl, sourceRealized, obtained⟩, ⟨rfl, rfl, recovered⟩⟩
    intro source reduced behavior realizes supports
    rcases realizes with ⟨rfl, rfl, _setup, _required⟩
    rcases supports with ⟨_source, rfl, _sourceRealized, _obtained⟩
    exact ⟨rfl, rfl, recovered⟩
  · rintro ⟨_bridge, realizes, supports, exhibits⟩
    exact ⟨supports.2.2.1, realizes.2.2.1, realizes.2.2.2, supports.2.2.2, exhibits.2.2⟩

/--
Actual setup, requirement, obtained resummation, and the recovery calculation
realize the derivational reduction without using an established endpoint.
-/
theorem realized_large_length_resummation_establishes_derivational_reduction
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget)
    (setup : model.LargeLengthSetup)
    (required :
      model.allOrderTwoBodyResummationRequiredAt
        model.resummedDescription model.system model.momentum model.regime)
    (obtained :
      model.resummedDescriptionObtainedAt
        model.resummedDescription model.system model.momentum model.regime)
    (recoveryCalculation :
      model.resummedDescriptionObtainedAt
          model.resummedDescription model.system model.momentum model.regime ->
        model.lowEnergyTargetRecoveredByAt
          model.lowEnergyTarget model.resummedDescription model.system
            model.momentum model.regime) :
    model.DirectLargeLengthResummationDerivationalReductionAt := by
  apply model.direct_reduction_iff_full_realization.mpr
  have recovered := recoveryCalculation obtained
  refine ⟨?_, ⟨rfl, rfl, setup, required⟩,
    ⟨rfl, rfl, obtained⟩, ⟨rfl, rfl, recovered⟩⟩
  intro source reduced behavior realizes supports
  rcases realizes with ⟨rfl, rfl, _setup, _required⟩
  rcases supports with ⟨_source, rfl, candidateObtained⟩
  exact ⟨rfl, rfl, recoveryCalculation candidateObtained⟩

end LargeScatteringLengthResummationCalculationModel

structure LargeScatteringLengthResummationTheory
    (Theory : Type uTheory)
    (System : Type uSystem)
    (Momentum : Type uMomentum)
    (Regime : Type uRegime)
    (ResummedDescription : Type uResummed)
    (LowEnergyTarget : Type uTarget) where
  theory : Theory
  model :
    LargeScatteringLengthResummationCalculationModel
      System Momentum Regime ResummedDescription LowEnergyTarget

structure LargeScatteringLengthResummationWorld
    (World : Type uWorld)
    (System : Type uSystem)
    (Momentum : Type uMomentum)
    (Regime : Type uRegime)
    (ResummedDescription : Type uResummed)
    (LowEnergyTarget : Type uTarget) where
  world : World
  model :
    LargeScatteringLengthResummationCalculationModel
      System Momentum Regime ResummedDescription LowEnergyTarget

inductive LargeScatteringLengthResummationClaim where
  | selectedLargeScatteringLengthResummationSemantics
  | largeLengthSetup
  | requirementCalculation
  | resummationCalculation
  | recoveryCalculation
  | routeApplicable
  | allOrderResummationRequired
  | resummedDescriptionObtained
  | lowEnergyTargetRecovered
  | establishedResummation
deriving DecidableEq, Repr

structure LargeScatteringLengthResummationInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (System : Type uSystem)
    (Momentum : Type uMomentum)
    (Regime : Type uRegime)
    (ResummedDescription : Type uResummed)
    (LowEnergyTarget : Type uTarget) where
  theoryUsesResummationModel :
    Theory →
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget →
      Prop
  resummationModelRepresentsWorld :
    LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget →
      World → Prop
  theoryClaim :
    Theory →
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget →
      LargeScatteringLengthResummationClaim → Prop
  physicalClaim :
    World →
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget →
      LargeScatteringLengthResummationClaim → Prop

/--
Shared semantics for the repeated large-length route.  Validity is scoped to
the selected system-momentum pair.  The exact meaning of the resummed object
and recovered target remains paper-local.
-/
structure LargeScatteringLengthResummationContext
    (System : Type uSystem)
    (Momentum : Type uMomentum)
    (Regime : Type uRegime)
    (ResummedDescription : Type uResummed)
    (LowEnergyTarget : Type uTarget) where
  selectedSystem : System
  selectedMomentum : Momentum
  selectedRegime : Regime
  selectedResummedDescription : ResummedDescription
  selectedLowEnergyTarget : LowEnergyTarget
  validity : ValidityContext (System × Momentum) Regime
  largeTwoBodyScatteringLengthAt : System → Regime → Prop
  allOrderTwoBodyResummationRequiredAt :
    ResummedDescription → System → Momentum → Regime → Prop
  resummedDescriptionObtainedAt :
    ResummedDescription → System → Momentum → Regime → Prop
  lowEnergyTargetRecoveredByAt :
    LowEnergyTarget →
      ResummedDescription → System → Momentum → Regime → Prop

namespace LargeScatteringLengthResummationContext

variable
  {System : Type uSystem}
  {Momentum : Type uMomentum}
  {Regime : Type uRegime}
  {ResummedDescription : Type uResummed}
  {LowEnergyTarget : Type uTarget}
  (context :
    LargeScatteringLengthResummationContext
      System Momentum Regime ResummedDescription LowEnergyTarget)

def LargeLengthSetupAt
    (system : System) (momentum : Momentum) (regime : Regime) : Prop :=
  context.validity.validAt (system, momentum) regime ∧
    context.largeTwoBodyScatteringLengthAt system regime

def ResummationRequirementCalculationAt
    (system : System) (momentum : Momentum) (regime : Regime)
    (resummedDescription : ResummedDescription) : Prop :=
  context.LargeLengthSetupAt system momentum regime →
    context.allOrderTwoBodyResummationRequiredAt
      resummedDescription system momentum regime

def AllOrderResummationCalculationAt
    (system : System) (momentum : Momentum) (regime : Regime)
    (resummedDescription : ResummedDescription) : Prop :=
  context.LargeLengthSetupAt system momentum regime →
    context.allOrderTwoBodyResummationRequiredAt
        resummedDescription system momentum regime →
      context.resummedDescriptionObtainedAt
        resummedDescription system momentum regime

def LowEnergyRecoveryCalculationAt
    (system : System) (momentum : Momentum) (regime : Regime)
    (resummedDescription : ResummedDescription)
    (lowEnergyTarget : LowEnergyTarget) : Prop :=
  context.resummedDescriptionObtainedAt
      resummedDescription system momentum regime →
    context.lowEnergyTargetRecoveredByAt
      lowEnergyTarget resummedDescription system momentum regime

def calculationModelAt
    (system : System) (momentum : Momentum) (regime : Regime)
    (resummedDescription : ResummedDescription)
    (lowEnergyTarget : LowEnergyTarget) :
    LargeScatteringLengthResummationCalculationModel
      System Momentum Regime ResummedDescription LowEnergyTarget where
  system := system
  momentum := momentum
  regime := regime
  resummedDescription := resummedDescription
  lowEnergyTarget := lowEnergyTarget
  validAt := context.validity.validAt
  largeTwoBodyScatteringLengthAt :=
    context.largeTwoBodyScatteringLengthAt
  allOrderTwoBodyResummationRequiredAt :=
    context.allOrderTwoBodyResummationRequiredAt
  resummedDescriptionObtainedAt :=
    context.resummedDescriptionObtainedAt
  lowEnergyTargetRecoveredByAt :=
    context.lowEnergyTargetRecoveredByAt

/--
The unique model fixed by the context's five selected physical objects.
-/
def selectedModel :
    LargeScatteringLengthResummationCalculationModel
      System Momentum Regime ResummedDescription LowEnergyTarget :=
  context.calculationModelAt context.selectedSystem context.selectedMomentum
    context.selectedRegime context.selectedResummedDescription
      context.selectedLowEnergyTarget

/-
The model retains the context-owned objects and exactly the context relations.
This proposition supplies no setup, resummation calculation, or recovery
result.
-/
def SelectedLargeScatteringLengthResummationSemanticsAt
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget) : Prop :=
  model = context.selectedModel

/-- Exact selected semantics together with the inhabited pre-calculation setup. -/
def SelectedLargeLengthSetupAt
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget) : Prop :=
  context.SelectedLargeScatteringLengthResummationSemanticsAt model ∧
    model.LargeLengthSetup

/--
The complete raw route at one exact model. This model-native form prevents a
candidate with copied index fields but changed relation families from
borrowing the route of the context-owned selected model.
-/
def SelectedLargeLengthResummationRouteApplicableAt
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget) : Prop :=
  context.SelectedLargeLengthSetupAt model ∧
    context.ResummationRequirementCalculationAt
      model.system model.momentum model.regime model.resummedDescription ∧
    context.AllOrderResummationCalculationAt
      model.system model.momentum model.regime model.resummedDescription ∧
    context.LowEnergyRecoveryCalculationAt
      model.system model.momentum model.regime model.resummedDescription
        model.lowEnergyTarget

def LargeLengthResummationRouteApplicableAt
    (system : System) (momentum : Momentum) (regime : Regime)
    (resummedDescription : ResummedDescription)
    (lowEnergyTarget : LowEnergyTarget) : Prop :=
  let model := context.calculationModelAt
    system momentum regime resummedDescription lowEnergyTarget
  context.SelectedLargeLengthResummationRouteApplicableAt model

/--
Ordinary structural semantics for one selected large-length resummation
route. Satisfaction retains the proof-free physical source description and
complete raw route; the explained phenomenon is the actually recovered
resummed low-energy behavior. This is distinct from the derivational
reduction relation below.
-/
def toStructuralExplanationContext
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget) :
    StructuralExplanationContext
      (LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget)
      (LargeLengthResummationSourceDescription
        System Momentum Regime ResummedDescription)
      (ResummedLowEnergyBehavior ResummedDescription LowEnergyTarget)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedLargeLengthResummationSourceDescription ∧
        scope = () ∧
          context.SelectedLargeLengthResummationRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedResummedLowEnergyBehavior ∧
        scope = () ∧
          candidate.NonvacuousLargeScatteringLengthResummationAt

/-- Ordinary structural explanation of one selected resummation route. -/
def DirectStructuralLargeLengthResummationExplanationAt
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget) : Prop :=
  (context.toStructuralExplanationContext model)
    |>.StructurallyExplains model
      model.selectedResummedLowEnergyBehavior ()

/--
Source-sensitive structural semantics for one selected resummation route.
The source constraint adds a typed paper-local derivation and its raw
realization relation without storing an established endpoint, ordinary
explanation, or derivational-reduction result.
-/
def toSourceStructuralExplanationContext
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget)
      (LargeLengthResummationExplanationSourceConstraint
        System Momentum Regime ResummedDescription Derivation)
      (ResummedLowEnergyBehavior ResummedDescription LowEnergyTarget)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedLargeLengthResummationExplanationSourceConstraint
            sourceDerivation derivationObtains ∧
        scope = () ∧
          derivationObtains sourceDerivation ∧
            context.SelectedLargeLengthResummationRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedResummedLowEnergyBehavior ∧
        scope = () ∧
          candidate.NonvacuousLargeScatteringLengthResummationAt

/-- Source-sensitive structural explanation of one selected resummation. -/
def DirectSourceStructuralLargeLengthResummationExplanationAt
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedResummedLowEnergyBehavior ()

/-- The selected route viewed as a nonvacuous derivational reduction. -/
def LargeLengthResummationDerivationalReductionAt
    (system : System) (momentum : Momentum) (regime : Regime)
    (resummedDescription : ResummedDescription)
    (lowEnergyTarget : LowEnergyTarget) : Prop :=
  let model := context.calculationModelAt
    system momentum regime resummedDescription lowEnergyTarget
  model.DirectLargeLengthResummationDerivationalReductionAt

/--
The selected direct result. Calculation contracts are reconstructed from the
realized requirement, obtained description, and recovered target rather than
stored in this endpoint.
-/
def EstablishedLargeScatteringLengthResummationAt
    (system : System) (momentum : Momentum) (regime : Regime)
    (resummedDescription : ResummedDescription)
    (lowEnergyTarget : LowEnergyTarget) : Prop :=
  let model := context.calculationModelAt
    system momentum regime resummedDescription lowEnergyTarget
  context.SelectedLargeScatteringLengthResummationSemanticsAt model ∧
    model.NonvacuousLargeScatteringLengthResummationAt

def ResummationClaimHoldsAt
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget)
    (claim : LargeScatteringLengthResummationClaim) : Prop :=
  match claim with
  | .selectedLargeScatteringLengthResummationSemantics =>
      context.SelectedLargeScatteringLengthResummationSemanticsAt model
  | .largeLengthSetup =>
      context.LargeLengthSetupAt
        model.system model.momentum model.regime
  | .requirementCalculation =>
      context.ResummationRequirementCalculationAt
        model.system model.momentum model.regime model.resummedDescription
  | .resummationCalculation =>
      context.AllOrderResummationCalculationAt
        model.system model.momentum model.regime model.resummedDescription
  | .recoveryCalculation =>
      context.LowEnergyRecoveryCalculationAt
        model.system model.momentum model.regime model.resummedDescription
          model.lowEnergyTarget
  | .routeApplicable =>
      context.LargeLengthResummationRouteApplicableAt
        model.system model.momentum model.regime model.resummedDescription
          model.lowEnergyTarget
  | .allOrderResummationRequired =>
      context.allOrderTwoBodyResummationRequiredAt
        model.resummedDescription model.system model.momentum model.regime
  | .resummedDescriptionObtained =>
      context.resummedDescriptionObtainedAt
        model.resummedDescription model.system model.momentum model.regime
  | .lowEnergyTargetRecovered =>
      context.lowEnergyTargetRecoveredByAt
        model.lowEnergyTarget model.resummedDescription model.system
          model.momentum model.regime
  | .establishedResummation =>
      context.EstablishedLargeScatteringLengthResummationAt
        model.system model.momentum model.regime model.resummedDescription
          model.lowEnergyTarget

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      LargeScatteringLengthResummationInterpretation
        Theory World System Momentum Regime ResummedDescription
          LowEnergyTarget) :
    TheoryModelContext
      (LargeScatteringLengthResummationWorld
        World System Momentum Regime ResummedDescription LowEnergyTarget)
      (LargeScatteringLengthResummationTheory
        Theory System Momentum Regime ResummedDescription LowEnergyTarget)
      (LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget)
      LargeScatteringLengthResummationClaim
      Unit where
  modelOf model theory :=
    model = theory.model ∧
      context.SelectedLargeLengthSetupAt model ∧
        interpretation.theoryUsesResummationModel theory.theory model
  represents model world _scope :=
    model = world.model ∧
      context.SelectedLargeLengthSetupAt model ∧
        interpretation.resummationModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.SelectedLargeScatteringLengthResummationSemanticsAt model ∧
      context.ResummationClaimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesResummationModel theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.resummationModelRepresentsWorld world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def resummationTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget) :
    LargeScatteringLengthResummationTheory
      Theory System Momentum Regime ResummedDescription LowEnergyTarget :=
  ⟨theory, model⟩

def resummationWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget) :
    LargeScatteringLengthResummationWorld
      World System Momentum Regime ResummedDescription LowEnergyTarget :=
  ⟨world, model⟩

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      LargeScatteringLengthResummationInterpretation
        Theory World System Momentum Regime ResummedDescription
          LowEnergyTarget)
    (theory : Theory)
    (world : World)
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (resummationTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (resummationWorldAt world model) ()

/--
Ground the exact selected model using the inhabited low-energy large-length
setup, paper-local theory use, world representation, and conditional
claim-transfer bridges. No all-orders requirement, resummation calculation,
recovery calculation, route, or established conclusion is assumed.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      LargeScatteringLengthResummationInterpretation
        Theory World System Momentum Regime ResummedDescription
          LowEnergyTarget)
    {theory : Theory}
    {world : World}
    {model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget}
    (selectedSetup : context.SelectedLargeLengthSetupAt model)
    (theoryUse :
      interpretation.theoryUsesResummationModel theory model)
    (worldRepresentation :
      interpretation.resummationModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.ResummationClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      ∀ claim,
        context.ResummationClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (resummationTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (resummationWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, worldTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_large_length_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      LargeScatteringLengthResummationInterpretation
        Theory World System Momentum Regime ResummedDescription
          LowEnergyTarget}
    {theory : Theory}
    {world : World}
    {model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedLargeLengthSetupAt model :=
  grounding.1.1.2.1

def TheoryModelGroundedLargeScatteringLengthResummationAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      LargeScatteringLengthResummationInterpretation
        Theory World System Momentum Regime ResummedDescription
          LowEnergyTarget)
    (theory : Theory)
    (world : World)
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget) : Prop :=
  context.EstablishedLargeScatteringLengthResummationAt
      model.system model.momentum model.regime model.resummedDescription
        model.lowEnergyTarget ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_and_calculations_make_route_applicable
    {system : System} {momentum : Momentum} {regime : Regime}
    {resummedDescription : ResummedDescription}
    {lowEnergyTarget : LowEnergyTarget}
    (selected :
      context.SelectedLargeScatteringLengthResummationSemanticsAt
        (context.calculationModelAt
          system momentum regime resummedDescription lowEnergyTarget))
    (setup : context.LargeLengthSetupAt system momentum regime)
    (requirement :
      context.ResummationRequirementCalculationAt
        system momentum regime resummedDescription)
    (resummation :
      context.AllOrderResummationCalculationAt
        system momentum regime resummedDescription)
    (recovery :
      context.LowEnergyRecoveryCalculationAt
        system momentum regime resummedDescription lowEnergyTarget) :
    context.LargeLengthResummationRouteApplicableAt
      system momentum regime resummedDescription lowEnergyTarget :=
  ⟨⟨selected, setup⟩, requirement, resummation, recovery⟩

/--
The requirement, all-orders resummation, and recovery calculations realize
the shared derivational reduction before any established result is formed.
-/
theorem applicable_route_realizes_large_length_resummation_derivational_reduction
    {system : System} {momentum : Momentum} {regime : Regime}
    {resummedDescription : ResummedDescription}
    {lowEnergyTarget : LowEnergyTarget}
    (route :
      context.LargeLengthResummationRouteApplicableAt
        system momentum regime resummedDescription lowEnergyTarget) :
    context.LargeLengthResummationDerivationalReductionAt
      system momentum regime resummedDescription lowEnergyTarget := by
  let model := context.calculationModelAt
    system momentum regime resummedDescription lowEnergyTarget
  have required := route.2.1 route.1.2
  have obtained := route.2.2.1 route.1.2 required
  have recoveryCalculation := route.2.2.2
  change model.DirectLargeLengthResummationDerivationalReductionAt
  apply model.realized_large_length_resummation_establishes_derivational_reduction
  · exact route.1.2
  · exact required
  · exact obtained
  · exact recoveryCalculation

/--
The complete raw route at an exact selected model directly exhibits actual
large-length setup, required all-orders resummation, obtained resummed
description, and recovered low-energy behavior.
-/
theorem
    selected_applicable_route_exhibits_nonvacuous_large_length_resummation
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget)
    (route :
      context.SelectedLargeLengthResummationRouteApplicableAt model) :
    model.NonvacuousLargeScatteringLengthResummationAt := by
  rcases route with
    ⟨⟨rfl, setup⟩, requirement, resummation, recovery⟩
  have required := requirement setup
  have obtained := resummation setup required
  have recovered := recovery obtained
  exact ⟨setup, required, obtained, recovered⟩

/--
The model-native raw route structurally explains the recovered low-energy
behavior without consuming an established endpoint or derivational-reduction
result.
-/
theorem
    selected_applicable_route_realizes_structural_large_length_resummation_explanation
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget)
    (route :
      context.SelectedLargeLengthResummationRouteApplicableAt model) :
    context.DirectStructuralLargeLengthResummationExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedLargeLengthResummationSourceDescription
      model.selectedResummedLowEnergyBehavior ()
  · exact ⟨rfl, rfl, rfl, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨candidateEq, _selectedConstraint, _scope, candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.selected_applicable_route_exhibits_nonvacuous_large_length_resummation
            model candidateRoute⟩

/--
A realized typed paper derivation and model-native raw route structurally
explain the recovered low-energy behavior without consuming an established
endpoint, ordinary explanation, or derivational-reduction result.
-/
theorem
    source_derivation_and_selected_applicable_route_realize_source_structural_large_length_resummation_explanation
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route :
      context.SelectedLargeLengthResummationRouteApplicableAt model) :
    context.DirectSourceStructuralLargeLengthResummationExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
    (model.selectedLargeLengthResummationExplanationSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedResummedLowEnergyBehavior ()
  · exact ⟨rfl, rfl, rfl, sourceRealized, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨candidateEq, _selectedConstraint, _scope, _sourceRealized,
        candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.selected_applicable_route_exhibits_nonvacuous_large_length_resummation
            model candidateRoute⟩

/-- A source-sensitive structural explanation exposes its paper derivation. -/
theorem
    source_structural_large_length_resummation_explanation_exposes_derivation
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralLargeLengthResummationExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary structural explanation. -/
theorem
    source_structural_large_length_resummation_explanation_entails_ordinary_explanation
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralLargeLengthResummationExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralLargeLengthResummationExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.selected_applicable_route_realizes_structural_large_length_resummation_explanation
        model satisfies.2.2.2.2

/-- Structural explanation entails the direct nonvacuous resummation result. -/
theorem
    structural_large_length_resummation_explanation_entails_nonvacuous_resummation
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget)
    (explanation :
      context.DirectStructuralLargeLengthResummationExplanationAt model) :
    model.NonvacuousLargeScatteringLengthResummationAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedResummedLowEnergyBehavior () explanation
  exact obtains.2.2.2

/--
A realized paper derivation and raw applicable route establish the
source-sensitive reduction without consuming an established or nonvacuous
resummation endpoint.
-/
theorem
    source_derivation_and_applicable_route_realize_source_large_length_resummation_derivational_reduction
    {system : System} {momentum : Momentum} {regime : Regime}
    {resummedDescription : ResummedDescription}
    {lowEnergyTarget : LowEnergyTarget}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route :
      context.LargeLengthResummationRouteApplicableAt
        system momentum regime resummedDescription lowEnergyTarget) :
    (context.calculationModelAt
      system momentum regime resummedDescription lowEnergyTarget)
      |>.DirectSourceLargeLengthResummationDerivationalReductionAt
        sourceDerivation derivationObtains := by
  let model := context.calculationModelAt
    system momentum regime resummedDescription lowEnergyTarget
  have required := route.2.1 route.1.2
  have obtained := route.2.2.1 route.1.2 required
  have recovered := route.2.2.2 obtained
  change model.DirectSourceLargeLengthResummationDerivationalReductionAt
    sourceDerivation derivationObtains
  apply (model.source_reduction_iff_full_realization sourceDerivation derivationObtains).mpr
  refine ⟨?_, ⟨rfl, rfl, route.1.2, required⟩,
    ⟨rfl, rfl, sourceRealized, obtained⟩, ⟨rfl, rfl, recovered⟩⟩
  intro source reduced behavior realizes supports
  rcases realizes with ⟨rfl, rfl, _setup, _required⟩
  rcases supports with ⟨_source, rfl, _sourceRealized, candidateObtained⟩
  exact ⟨rfl, rfl, route.2.2.2 candidateObtained⟩

/-- A source-sensitive reduction exposes its paper-local derivation. -/
theorem
    source_large_length_resummation_derivational_reduction_exposes_source_derivation
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (reduction :
      model.DirectSourceLargeLengthResummationDerivationalReductionAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation :=
  reduction.1

/--
Forgetting paper-local derivation provenance retains the ordinary large-
scattering-length derivational reduction.
-/
theorem
    source_large_length_resummation_derivational_reduction_entails_ordinary_reduction
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (sourceReduction :
      model.DirectSourceLargeLengthResummationDerivationalReductionAt
        sourceDerivation derivationObtains) :
    model.DirectLargeLengthResummationDerivationalReductionAt :=
  sourceReduction.2

/-- Source-sensitive reduction exposes the selected recovered behavior. -/
theorem
    source_large_length_resummation_derivational_reduction_exposes_recovered_behavior
    (model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (reduction :
      model.DirectSourceLargeLengthResummationDerivationalReductionAt
        sourceDerivation derivationObtains) :
    (model.toSourceSensitiveDerivationalReductionContext
      sourceDerivation derivationObtains).macroExhibits
        model.selectedLargeLengthLowEnergyDescription
          model.selectedResummedLowEnergyBehavior :=
  ⟨rfl, rfl, reduction.2.2.2.2⟩

theorem applicable_route_establishes_large_length_resummation
    {system : System} {momentum : Momentum} {regime : Regime}
    {resummedDescription : ResummedDescription}
    {lowEnergyTarget : LowEnergyTarget}
    (route :
      context.LargeLengthResummationRouteApplicableAt
        system momentum regime resummedDescription lowEnergyTarget) :
    context.EstablishedLargeScatteringLengthResummationAt
      system momentum regime resummedDescription lowEnergyTarget := by
  have required := route.2.1 route.1.2
  have resummed := route.2.2.1 route.1.2 required
  have recovered := route.2.2.2 resummed
  exact ⟨route.1.1, route.1.2, required, resummed, recovered⟩

theorem established_large_length_resummation_iff_selected_and_nonvacuous
    {system : System} {momentum : Momentum} {regime : Regime}
    {resummedDescription : ResummedDescription}
    {lowEnergyTarget : LowEnergyTarget} :
    context.EstablishedLargeScatteringLengthResummationAt
        system momentum regime resummedDescription lowEnergyTarget ↔
      let model := context.calculationModelAt
        system momentum regime resummedDescription lowEnergyTarget
      context.SelectedLargeScatteringLengthResummationSemanticsAt model ∧
        model.NonvacuousLargeScatteringLengthResummationAt :=
  Iff.rfl

theorem established_resummation_exposes_setup
    {system : System} {momentum : Momentum} {regime : Regime}
    {resummedDescription : ResummedDescription}
    {lowEnergyTarget : LowEnergyTarget}
    (established :
      context.EstablishedLargeScatteringLengthResummationAt
        system momentum regime resummedDescription lowEnergyTarget) :
    context.LargeLengthSetupAt system momentum regime :=
  established.2.1

theorem established_resummation_exposes_requirement_calculation
    {system : System} {momentum : Momentum} {regime : Regime}
    {resummedDescription : ResummedDescription}
    {lowEnergyTarget : LowEnergyTarget}
    (established :
      context.EstablishedLargeScatteringLengthResummationAt
        system momentum regime resummedDescription lowEnergyTarget) :
    context.ResummationRequirementCalculationAt
      system momentum regime resummedDescription :=
  fun _setup => established.2.2.1

theorem established_resummation_exposes_resummation_calculation
    {system : System} {momentum : Momentum} {regime : Regime}
    {resummedDescription : ResummedDescription}
    {lowEnergyTarget : LowEnergyTarget}
    (established :
      context.EstablishedLargeScatteringLengthResummationAt
        system momentum regime resummedDescription lowEnergyTarget) :
    context.AllOrderResummationCalculationAt
      system momentum regime resummedDescription :=
  fun _setup _required => established.2.2.2.1

theorem established_resummation_exposes_recovery_calculation
    {system : System} {momentum : Momentum} {regime : Regime}
    {resummedDescription : ResummedDescription}
    {lowEnergyTarget : LowEnergyTarget}
    (established :
      context.EstablishedLargeScatteringLengthResummationAt
        system momentum regime resummedDescription lowEnergyTarget) :
    context.LowEnergyRecoveryCalculationAt
      system momentum regime resummedDescription lowEnergyTarget :=
  fun _obtained => established.2.2.2.2

theorem established_resummation_exposes_complete_route
    {system : System} {momentum : Momentum} {regime : Regime}
    {resummedDescription : ResummedDescription}
    {lowEnergyTarget : LowEnergyTarget}
    (established :
      context.EstablishedLargeScatteringLengthResummationAt
        system momentum regime resummedDescription lowEnergyTarget) :
    context.LargeLengthResummationRouteApplicableAt
      system momentum regime resummedDescription lowEnergyTarget := by
  exact
    ⟨⟨established.1, established.2.1⟩,
      (fun _setup => established.2.2.1),
      (fun _setup _required => established.2.2.2.1),
      (fun _obtained => established.2.2.2.2)⟩

theorem established_resummation_exposes_required_resummed_and_recovered
    {system : System} {momentum : Momentum} {regime : Regime}
    {resummedDescription : ResummedDescription}
    {lowEnergyTarget : LowEnergyTarget}
    (established :
      context.EstablishedLargeScatteringLengthResummationAt
        system momentum regime resummedDescription lowEnergyTarget) :
    context.allOrderTwoBodyResummationRequiredAt
        resummedDescription system momentum regime ∧
      context.resummedDescriptionObtainedAt
          resummedDescription system momentum regime ∧
        context.lowEnergyTargetRecoveredByAt
          lowEnergyTarget resummedDescription system momentum regime :=
  established.2.2

/--
An established context route becomes a direct result on one calculation model
only after the model is certified to be the context's exact selected model.
The certificate prevents a coincidental tuple of indices from being promoted
to the paper-local physical model.
-/
theorem
    established_resummation_and_selected_model_exhibit_nonvacuous_large_scattering_length_resummation
    {model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget}
    (selected :
      context.SelectedLargeScatteringLengthResummationSemanticsAt model)
    (established :
      context.EstablishedLargeScatteringLengthResummationAt
        model.system model.momentum model.regime model.resummedDescription
          model.lowEnergyTarget) :
    model.NonvacuousLargeScatteringLengthResummationAt := by
  have rebuiltSelected := established.1
  have modelEq :
      model = context.calculationModelAt
        model.system model.momentum model.regime model.resummedDescription
          model.lowEnergyTarget :=
    selected.trans rebuiltSelected.symm
  rw [modelEq]
  exact established.2

theorem established_resummation_realizes_every_shared_claim
    {system : System} {momentum : Momentum} {regime : Regime}
    {resummedDescription : ResummedDescription}
    {lowEnergyTarget : LowEnergyTarget}
    (established :
      context.EstablishedLargeScatteringLengthResummationAt
        system momentum regime resummedDescription lowEnergyTarget) :
    let model :=
      context.calculationModelAt
        system momentum regime resummedDescription lowEnergyTarget
    ∀ claim, context.ResummationClaimHoldsAt model claim := by
  dsimp only
  intro claim
  cases claim with
  | selectedLargeScatteringLengthResummationSemantics => exact established.1
  | largeLengthSetup => exact established.2.1
  | requirementCalculation => exact fun _setup => established.2.2.1
  | resummationCalculation => exact fun _setup _required => established.2.2.2.1
  | recoveryCalculation => exact fun _obtained => established.2.2.2.2
  | routeApplicable =>
      exact context.established_resummation_exposes_complete_route established
  | allOrderResummationRequired => exact established.2.2.1
  | resummedDescriptionObtained => exact established.2.2.2.1
  | lowEnergyTargetRecovered => exact established.2.2.2.2
  | establishedResummation => exact established

theorem established_resummation_and_grounding_establish_grounded_resummation
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      LargeScatteringLengthResummationInterpretation
        Theory World System Momentum Regime ResummedDescription
          LowEnergyTarget}
    {theory : Theory}
    {world : World}
    {model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget}
    (established :
      context.EstablishedLargeScatteringLengthResummationAt
        model.system model.momentum model.regime model.resummedDescription
          model.lowEnergyTarget)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedLargeScatteringLengthResummationAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_resummation_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      LargeScatteringLengthResummationInterpretation
        Theory World System Momentum Regime ResummedDescription
          LowEnergyTarget}
    {theory : Theory}
    {world : World}
    {model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget}
    (grounded :
      context.TheoryModelGroundedLargeScatteringLengthResummationAt
        interpretation theory world model) :
    context.LargeLengthResummationRouteApplicableAt
      model.system model.momentum model.regime model.resummedDescription
        model.lowEnergyTarget :=
  context.established_resummation_exposes_complete_route grounded.1

theorem grounded_resummation_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      LargeScatteringLengthResummationInterpretation
        Theory World System Momentum Regime ResummedDescription
          LowEnergyTarget}
    {theory : Theory}
    {world : World}
    {model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget}
    (grounded :
      context.TheoryModelGroundedLargeScatteringLengthResummationAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_resummation_transfers_all_claims
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      LargeScatteringLengthResummationInterpretation
        Theory World System Momentum Regime ResummedDescription
          LowEnergyTarget}
    {theory : Theory}
    {world : World}
    {model :
      LargeScatteringLengthResummationCalculationModel
        System Momentum Regime ResummedDescription LowEnergyTarget}
    (grounded :
      context.TheoryModelGroundedLargeScatteringLengthResummationAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (resummationTheoryAt theory model) claim ()) ∧
        (context.toTheoryModelContext interpretation
        |>.trueIn
          (resummationWorldAt world model) claim ()) := by
  intro claim
  have modelConclusion :
      context.toTheoryModelContext interpretation
        |>.modelEntails model claim () :=
    by
      have selected := grounded.2.1.1.2.1.1
      have rebuiltModel :
          context.calculationModelAt model.system model.momentum model.regime
              model.resummedDescription model.lowEnergyTarget = model := by
        exact grounded.1.1.trans selected.symm
      refine ⟨selected, ?_⟩
      simpa only [rebuiltModel] using
        context.established_resummation_realizes_every_shared_claim
          grounded.1 claim
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (resummationTheoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (resummationWorldAt world model)
        claim () modelConclusion grounded.2.2⟩

namespace Countermodels

/-!
The following reduced readout keeps the common two-body content of the two
independent clients.  `Q R < 1` is the low-energy condition, `Q |a| = 1`
places the selected momentum at inverse-scattering-length order, and an
unsuppressed first omitted graph records why a finite leading expansion is
inadequate.  The complex inverse/resummed-object equations cover both a
bubble sum and a dressed propagator without identifying those calculations.
The target equations are the leading scattering-length amplitude, with its
normalization and theory/world comparisons kept explicit.
-/
structure ReducedLargeLengthReadout where
  interactionRangeValue : Real
  scatteringLengthMagnitudeValue : Real
  inverseScatteringLengthValue : Real
  momentumValue : Real
  cutoffValue : Real
  retainedGraphOrder : Nat
  leadingGraphMagnitudeValue : Real
  firstOmittedGraphMagnitudeValue : Real
  bareInverseRealValue : Real
  bareInverseImaginaryValue : Real
  loopCorrectionRealValue : Real
  loopCorrectionImaginaryValue : Real
  resummedInverseRealValue : Real
  resummedInverseImaginaryValue : Real
  resummedObjectRealValue : Real
  resummedObjectImaginaryValue : Real
  targetNormalizationValue : Real
  targetAmplitudeRealValue : Real
  targetAmplitudeImaginaryValue : Real
  theoryTargetRealValue : Real
  theoryTargetImaginaryValue : Real
  worldTargetRealValue : Real
  worldTargetImaginaryValue : Real
  theoryModelMismatchValue : Real
  modelWorldMismatchValue : Real

def ReducedLargeLengthReadout.ControlledLargeLengthSetupAt
    (readout : ReducedLargeLengthReadout) : Prop :=
  0 < readout.interactionRangeValue ∧
    0 < readout.scatteringLengthMagnitudeValue ∧
      readout.interactionRangeValue <
        readout.scatteringLengthMagnitudeValue ∧
        0 < readout.inverseScatteringLengthValue ∧
          readout.scatteringLengthMagnitudeValue *
              readout.inverseScatteringLengthValue = 1 ∧
            0 < readout.momentumValue ∧
              readout.momentumValue *
                  readout.scatteringLengthMagnitudeValue = 1 ∧
                readout.momentumValue *
                    readout.interactionRangeValue < 1 ∧
                  readout.momentumValue < readout.cutoffValue

def ReducedLargeLengthReadout.AllOrderRequirementAt
    (readout : ReducedLargeLengthReadout) : Prop :=
  0 < readout.retainedGraphOrder ∧
    0 < readout.leadingGraphMagnitudeValue ∧
      readout.firstOmittedGraphMagnitudeValue =
        readout.leadingGraphMagnitudeValue

def ReducedLargeLengthReadout.ResummedDescriptionAt
    (readout : ReducedLargeLengthReadout) : Prop :=
  readout.resummedInverseRealValue =
      readout.bareInverseRealValue +
        readout.loopCorrectionRealValue ∧
    readout.resummedInverseImaginaryValue =
      readout.bareInverseImaginaryValue +
        readout.loopCorrectionImaginaryValue ∧
      0 < readout.resummedInverseRealValue ^ 2 +
          readout.resummedInverseImaginaryValue ^ 2 ∧
        readout.resummedInverseRealValue *
            readout.resummedObjectRealValue -
          readout.resummedInverseImaginaryValue *
            readout.resummedObjectImaginaryValue = 1 ∧
          readout.resummedInverseRealValue *
              readout.resummedObjectImaginaryValue +
            readout.resummedInverseImaginaryValue *
              readout.resummedObjectRealValue = 0

def ReducedLargeLengthReadout.RecoveredLeadingTargetAt
    (readout : ReducedLargeLengthReadout) : Prop :=
  readout.inverseScatteringLengthValue *
      readout.targetAmplitudeRealValue -
    readout.momentumValue *
      readout.targetAmplitudeImaginaryValue = -1 ∧
    readout.inverseScatteringLengthValue *
        readout.targetAmplitudeImaginaryValue +
      readout.momentumValue *
        readout.targetAmplitudeRealValue = 0

def ReducedLargeLengthReadout.LowEnergyRecoveryAt
    (readout : ReducedLargeLengthReadout) : Prop :=
  0 < readout.targetNormalizationValue ∧
    readout.targetAmplitudeRealValue =
      readout.targetNormalizationValue *
        readout.resummedObjectRealValue ∧
      readout.targetAmplitudeImaginaryValue =
        readout.targetNormalizationValue *
          readout.resummedObjectImaginaryValue ∧
        readout.RecoveredLeadingTargetAt

def ReducedLargeLengthReadout.CompleteResummationRouteAt
    (readout : ReducedLargeLengthReadout) : Prop :=
  readout.ControlledLargeLengthSetupAt ∧
    readout.AllOrderRequirementAt ∧
      readout.ResummedDescriptionAt ∧
        readout.LowEnergyRecoveryAt

def ReducedLargeLengthReadout.TheoryModelGroundedAt
    (readout : ReducedLargeLengthReadout) : Prop :=
  readout.theoryModelMismatchValue = 0 ∧
    readout.modelWorldMismatchValue = 0

def ReducedLargeLengthReadout.TheoryAndWorldTargetClaimsAt
    (readout : ReducedLargeLengthReadout) : Prop :=
  readout.theoryTargetRealValue =
      readout.targetAmplitudeRealValue ∧
    readout.theoryTargetImaginaryValue =
      readout.targetAmplitudeImaginaryValue ∧
      readout.worldTargetRealValue =
        readout.targetAmplitudeRealValue ∧
        readout.worldTargetImaginaryValue =
          readout.targetAmplitudeImaginaryValue

def ReducedLargeLengthReadout.ImplicationValuedCalculationsAt
    (readout : ReducedLargeLengthReadout) : Prop :=
  (readout.ControlledLargeLengthSetupAt →
      readout.AllOrderRequirementAt) ∧
    (readout.ControlledLargeLengthSetupAt →
      readout.AllOrderRequirementAt →
        readout.ResummedDescriptionAt) ∧
      (readout.ResummedDescriptionAt →
        readout.LowEnergyRecoveryAt)

noncomputable def completeReducedLargeLengthReadout :
    ReducedLargeLengthReadout where
  interactionRangeValue := 1
  scatteringLengthMagnitudeValue := 4
  inverseScatteringLengthValue := 1 / 4
  momentumValue := 1 / 4
  cutoffValue := 4
  retainedGraphOrder := 1
  leadingGraphMagnitudeValue := 1
  firstOmittedGraphMagnitudeValue := 1
  bareInverseRealValue := -1 / 4
  bareInverseImaginaryValue := 0
  loopCorrectionRealValue := 0
  loopCorrectionImaginaryValue := -1 / 4
  resummedInverseRealValue := -1 / 4
  resummedInverseImaginaryValue := -1 / 4
  resummedObjectRealValue := -2
  resummedObjectImaginaryValue := 2
  targetNormalizationValue := 1
  targetAmplitudeRealValue := -2
  targetAmplitudeImaginaryValue := 2
  theoryTargetRealValue := -2
  theoryTargetImaginaryValue := 2
  worldTargetRealValue := -2
  worldTargetImaginaryValue := 2
  theoryModelMismatchValue := 0
  modelWorldMismatchValue := 0

noncomputable def setupWithoutAllOrderRequirement :
    ReducedLargeLengthReadout :=
  { completeReducedLargeLengthReadout with
    firstOmittedGraphMagnitudeValue := 1 / 2 }

noncomputable def requirementWithoutResummedDescription :
    ReducedLargeLengthReadout :=
  { completeReducedLargeLengthReadout with
    resummedObjectRealValue := 0
    resummedObjectImaginaryValue := 0 }

noncomputable def resummedDescriptionWithoutRecovery :
    ReducedLargeLengthReadout :=
  { completeReducedLargeLengthReadout with
    targetAmplitudeRealValue := 0
    targetAmplitudeImaginaryValue := 0 }

noncomputable def absentLargeLengthScaleReadout :
    ReducedLargeLengthReadout :=
  { completeReducedLargeLengthReadout with
    interactionRangeValue := 4
    firstOmittedGraphMagnitudeValue := 1 / 2
    resummedObjectRealValue := 0
    resummedObjectImaginaryValue := 0
    targetAmplitudeRealValue := 0
    targetAmplitudeImaginaryValue := 0 }

noncomputable def recoveredTargetWithoutRoute :
    ReducedLargeLengthReadout :=
  { completeReducedLargeLengthReadout with
    firstOmittedGraphMagnitudeValue := 1 / 2
    resummedObjectRealValue := 0
    resummedObjectImaginaryValue := 0 }

noncomputable def completedRouteWithoutGrounding :
    ReducedLargeLengthReadout :=
  { completeReducedLargeLengthReadout with
    theoryModelMismatchValue := 1
    modelWorldMismatchValue := 1 }

theorem complete_reduced_large_length_readout_realizes_route_target_and_grounding :
    completeReducedLargeLengthReadout.CompleteResummationRouteAt ∧
      completeReducedLargeLengthReadout.TheoryAndWorldTargetClaimsAt ∧
        completeReducedLargeLengthReadout.TheoryModelGroundedAt := by
  norm_num [ReducedLargeLengthReadout.CompleteResummationRouteAt,
    ReducedLargeLengthReadout.ControlledLargeLengthSetupAt,
    ReducedLargeLengthReadout.AllOrderRequirementAt,
    ReducedLargeLengthReadout.ResummedDescriptionAt,
    ReducedLargeLengthReadout.LowEnergyRecoveryAt,
    ReducedLargeLengthReadout.RecoveredLeadingTargetAt,
    ReducedLargeLengthReadout.TheoryAndWorldTargetClaimsAt,
    ReducedLargeLengthReadout.TheoryModelGroundedAt,
    completeReducedLargeLengthReadout]
  rfl

theorem large_length_setup_does_not_supply_resummation_requirement :
    setupWithoutAllOrderRequirement.ControlledLargeLengthSetupAt ∧
      ¬setupWithoutAllOrderRequirement.AllOrderRequirementAt := by
  norm_num [ReducedLargeLengthReadout.ControlledLargeLengthSetupAt,
    ReducedLargeLengthReadout.AllOrderRequirementAt,
    setupWithoutAllOrderRequirement, completeReducedLargeLengthReadout]
  rfl

theorem resummation_requirement_does_not_supply_resummed_description :
    requirementWithoutResummedDescription.ControlledLargeLengthSetupAt ∧
      requirementWithoutResummedDescription.AllOrderRequirementAt ∧
        ¬requirementWithoutResummedDescription.ResummedDescriptionAt := by
  norm_num [ReducedLargeLengthReadout.ControlledLargeLengthSetupAt,
    ReducedLargeLengthReadout.AllOrderRequirementAt,
    ReducedLargeLengthReadout.ResummedDescriptionAt,
    requirementWithoutResummedDescription,
    completeReducedLargeLengthReadout]
  rfl

theorem resummed_description_does_not_supply_low_energy_recovery :
    resummedDescriptionWithoutRecovery.ControlledLargeLengthSetupAt ∧
      resummedDescriptionWithoutRecovery.AllOrderRequirementAt ∧
        resummedDescriptionWithoutRecovery.ResummedDescriptionAt ∧
          ¬resummedDescriptionWithoutRecovery.LowEnergyRecoveryAt := by
  norm_num [ReducedLargeLengthReadout.ControlledLargeLengthSetupAt,
    ReducedLargeLengthReadout.AllOrderRequirementAt,
    ReducedLargeLengthReadout.ResummedDescriptionAt,
    ReducedLargeLengthReadout.LowEnergyRecoveryAt,
    ReducedLargeLengthReadout.RecoveredLeadingTargetAt,
    resummedDescriptionWithoutRecovery,
    completeReducedLargeLengthReadout]
  rfl

theorem implication_valued_calculations_without_setup_are_not_applicable :
    absentLargeLengthScaleReadout.ImplicationValuedCalculationsAt ∧
      ¬absentLargeLengthScaleReadout.ControlledLargeLengthSetupAt ∧
        ¬absentLargeLengthScaleReadout.CompleteResummationRouteAt := by
  norm_num [ReducedLargeLengthReadout.ImplicationValuedCalculationsAt,
    ReducedLargeLengthReadout.ControlledLargeLengthSetupAt,
    ReducedLargeLengthReadout.AllOrderRequirementAt,
    ReducedLargeLengthReadout.ResummedDescriptionAt,
    ReducedLargeLengthReadout.LowEnergyRecoveryAt,
    ReducedLargeLengthReadout.RecoveredLeadingTargetAt,
    ReducedLargeLengthReadout.CompleteResummationRouteAt,
    absentLargeLengthScaleReadout, completeReducedLargeLengthReadout]

theorem recovered_target_does_not_reconstruct_resummation_route :
    recoveredTargetWithoutRoute.ControlledLargeLengthSetupAt ∧
      recoveredTargetWithoutRoute.RecoveredLeadingTargetAt ∧
        ¬recoveredTargetWithoutRoute.CompleteResummationRouteAt := by
  norm_num [ReducedLargeLengthReadout.ControlledLargeLengthSetupAt,
    ReducedLargeLengthReadout.RecoveredLeadingTargetAt,
    ReducedLargeLengthReadout.CompleteResummationRouteAt,
    ReducedLargeLengthReadout.AllOrderRequirementAt,
    ReducedLargeLengthReadout.ResummedDescriptionAt,
    ReducedLargeLengthReadout.LowEnergyRecoveryAt,
    recoveredTargetWithoutRoute, completeReducedLargeLengthReadout]
  rfl

theorem completed_resummation_does_not_supply_theory_model_grounding :
    completedRouteWithoutGrounding.CompleteResummationRouteAt ∧
      ¬completedRouteWithoutGrounding.TheoryModelGroundedAt := by
  norm_num [ReducedLargeLengthReadout.CompleteResummationRouteAt,
    ReducedLargeLengthReadout.ControlledLargeLengthSetupAt,
    ReducedLargeLengthReadout.AllOrderRequirementAt,
    ReducedLargeLengthReadout.ResummedDescriptionAt,
    ReducedLargeLengthReadout.LowEnergyRecoveryAt,
    ReducedLargeLengthReadout.RecoveredLeadingTargetAt,
    ReducedLargeLengthReadout.TheoryModelGroundedAt,
    completedRouteWithoutGrounding, completeReducedLargeLengthReadout]
  rfl

theorem theory_and_world_target_claims_do_not_reconstruct_resummation_route :
    recoveredTargetWithoutRoute.TheoryAndWorldTargetClaimsAt ∧
      recoveredTargetWithoutRoute.RecoveredLeadingTargetAt ∧
        ¬recoveredTargetWithoutRoute.CompleteResummationRouteAt := by
  norm_num [ReducedLargeLengthReadout.TheoryAndWorldTargetClaimsAt,
    ReducedLargeLengthReadout.RecoveredLeadingTargetAt,
    ReducedLargeLengthReadout.CompleteResummationRouteAt,
    ReducedLargeLengthReadout.ControlledLargeLengthSetupAt,
    ReducedLargeLengthReadout.AllOrderRequirementAt,
    ReducedLargeLengthReadout.ResummedDescriptionAt,
    ReducedLargeLengthReadout.LowEnergyRecoveryAt,
    recoveredTargetWithoutRoute, completeReducedLargeLengthReadout]

/-- A missing validity premise makes all implication-valued calculations vacuous. -/
def absentLargeLengthSetupContext :
    LargeScatteringLengthResummationContext Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedMomentum := ()
  selectedRegime := ()
  selectedResummedDescription := ()
  selectedLowEnergyTarget := ()
  validity := { validAt := fun _ _ => False }
  largeTwoBodyScatteringLengthAt := fun _ _ => True
  allOrderTwoBodyResummationRequiredAt := fun _ _ _ _ => False
  resummedDescriptionObtainedAt := fun _ _ _ _ => False
  lowEnergyTargetRecoveredByAt := fun _ _ _ _ _ => False

/-- A declared recovered target with no valid large-length source setup. -/
def recoveredTargetWithoutResummationContext :
    LargeScatteringLengthResummationContext Unit Unit Unit Unit Unit :=
  { absentLargeLengthSetupContext with
    lowEnergyTargetRecoveredByAt := fun _ _ _ _ _ => True }

def recoveredTargetWithoutResummationModel :=
  recoveredTargetWithoutResummationContext.selectedModel

theorem
    recovered_target_without_large_length_route_does_not_realize_derivational_reduction :
    (recoveredTargetWithoutResummationModel.toDerivationalReductionContext
        |>.macroExhibits
          recoveredTargetWithoutResummationModel.selectedLargeLengthLowEnergyDescription
            recoveredTargetWithoutResummationModel.selectedResummedLowEnergyBehavior) ∧
      ¬(recoveredTargetWithoutResummationContext
        |>.LargeLengthResummationRouteApplicableAt () () () () ()) ∧
        ¬(recoveredTargetWithoutResummationModel
          |>.DirectLargeLengthResummationDerivationalReductionAt) := by
  have exhibited :
      recoveredTargetWithoutResummationModel.toDerivationalReductionContext
        |>.macroExhibits
          recoveredTargetWithoutResummationModel.selectedLargeLengthLowEnergyDescription
            recoveredTargetWithoutResummationModel.selectedResummedLowEnergyBehavior :=
    ⟨rfl, rfl, trivial⟩
  have noRoute :
      ¬(recoveredTargetWithoutResummationContext
        |>.LargeLengthResummationRouteApplicableAt () () () () ()) := by
    intro route
    exact route.1.2.1
  have noReduction :
      ¬(recoveredTargetWithoutResummationModel
        |>.DirectLargeLengthResummationDerivationalReductionAt) := by
    intro reduction
    have setup := reduction.1
    exact setup.1
  exact ⟨exhibited, noRoute, noReduction⟩

/-- Grounding can hold after setup but before any resummation output. -/
def groundedWithoutResummationContext :
    LargeScatteringLengthResummationContext Unit Unit Unit Unit Unit where
  selectedSystem := ()
  selectedMomentum := ()
  selectedRegime := ()
  selectedResummedDescription := ()
  selectedLowEnergyTarget := ()
  validity := { validAt := fun _ _ => True }
  largeTwoBodyScatteringLengthAt := fun _ _ => True
  allOrderTwoBodyResummationRequiredAt := fun _ _ _ _ => False
  resummedDescriptionObtainedAt := fun _ _ _ _ => False
  lowEnergyTargetRecoveredByAt := fun _ _ _ _ _ => False

def allResummationClaimsDeclaredTrue :
    LargeScatteringLengthResummationInterpretation
      Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesResummationModel := fun _ _ => True
  resummationModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem absent_large_length_setup_cannot_supply_theory_model_grounding :
    ¬absentLargeLengthSetupContext.TheoryModelGroundingAt
      allResummationClaimsDeclaredTrue () ()
        absentLargeLengthSetupContext.selectedModel := by
  intro grounding
  have selectedSetup :=
    absentLargeLengthSetupContext
      |>.theory_model_grounding_exposes_selected_large_length_setup grounding
  exact selectedSetup.2.1

def selectedGroundingWithoutResummationRoute :
    groundedWithoutResummationContext.TheoryModelGroundingAt
      allResummationClaimsDeclaredTrue () ()
      groundedWithoutResummationContext.selectedModel := by
  apply
    groundedWithoutResummationContext.theory_model_inputs_establish_grounding
      allResummationClaimsDeclaredTrue
  · exact ⟨rfl, trivial, trivial⟩
  · trivial
  · trivial
  · intro _claim _modelClaim
    trivial
  · intro _claim _modelClaim
    trivial

theorem theory_model_grounding_does_not_supply_resummation_route :
    groundedWithoutResummationContext.TheoryModelGroundingAt
        allResummationClaimsDeclaredTrue () ()
        groundedWithoutResummationContext.selectedModel ∧
      ¬groundedWithoutResummationContext.LargeLengthResummationRouteApplicableAt
        () () () () () := by
  refine ⟨selectedGroundingWithoutResummationRoute, ?_⟩
  intro route
  exact route.2.1 route.1.2

theorem
    implication_valued_calculations_without_setup_do_not_exhibit_nonvacuous_large_length_resummation :
    absentLargeLengthSetupContext.ResummationRequirementCalculationAt
          () () () () ∧
      absentLargeLengthSetupContext.AllOrderResummationCalculationAt
            () () () () ∧
        absentLargeLengthSetupContext.LowEnergyRecoveryCalculationAt
              () () () () () ∧
          ¬(absentLargeLengthSetupContext.selectedModel
              |>.NonvacuousLargeScatteringLengthResummationAt) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro obtained
    exact False.elim obtained
  · intro direct
    exact direct.1.1

theorem theory_and_world_resummation_claims_do_not_reconstruct_route :
    let model := groundedWithoutResummationContext.selectedModel
    let semantics :=
      groundedWithoutResummationContext.toTheoryModelContext
        allResummationClaimsDeclaredTrue
    (∀ claim,
      semantics.theoryEntails (resummationTheoryAt () model) claim ()) ∧
      (∀ claim,
        semantics.trueIn (resummationWorldAt () model) claim ()) ∧
        ¬groundedWithoutResummationContext.LargeLengthResummationRouteApplicableAt
          () () () () () := by
  dsimp
  constructor
  · intro _claim
    exact ⟨trivial, trivial⟩
  · constructor
    · intro _claim
      exact ⟨trivial, trivial⟩
    · intro route
      exact route.2.1 route.1.2

/--
A finite large-length model realizing the complete selected route. Every
selected object participates in at least one satisfied route predicate, and
each relation family has a true selected instance before it is mutated.
-/
def selectedResummationSemanticsContext :
    LargeScatteringLengthResummationContext Bool Bool Bool Bool Bool where
  selectedSystem := true
  selectedMomentum := true
  selectedRegime := true
  selectedResummedDescription := true
  selectedLowEnergyTarget := true
  validity :=
    { validAt := fun systemMomentum regime =>
        systemMomentum.1 && systemMomentum.2 && regime }
  largeTwoBodyScatteringLengthAt :=
    fun system regime => system && regime
  allOrderTwoBodyResummationRequiredAt :=
    fun description system momentum regime =>
      description && system && momentum && regime
  resummedDescriptionObtainedAt :=
    fun description system momentum regime =>
      description && system && momentum && regime
  lowEnergyTargetRecoveredByAt :=
    fun target description system momentum regime =>
      target && description && system && momentum && regime

def selectedResummationSemanticsModel :=
  selectedResummationSemanticsContext.selectedModel

def changedResummationSystemModel :=
  { selectedResummationSemanticsModel with system := false }

def changedResummationMomentumModel :=
  { selectedResummationSemanticsModel with momentum := false }

def changedResummationRegimeModel :=
  { selectedResummationSemanticsModel with regime := false }

def changedResummedDescriptionModel :=
  { selectedResummationSemanticsModel with resummedDescription := false }

def changedLowEnergyTargetModel :=
  { selectedResummationSemanticsModel with lowEnergyTarget := false }

def changedResummationValidityModel :=
  { selectedResummationSemanticsModel with validAt := fun _ _ => False }

def changedLargeLengthRelationModel :=
  { selectedResummationSemanticsModel with
      largeTwoBodyScatteringLengthAt := fun _ _ => False }

def changedResummationRequirementModel :=
  { selectedResummationSemanticsModel with
      allOrderTwoBodyResummationRequiredAt := fun _ _ _ _ => False }

def changedResummedDescriptionRelationModel :=
  { selectedResummationSemanticsModel with
      resummedDescriptionObtainedAt := fun _ _ _ _ => False }

def changedLowEnergyRecoveryRelationModel :=
  { selectedResummationSemanticsModel with
      lowEnergyTargetRecoveredByAt := fun _ _ _ _ _ => False }

def selectedResummationSemanticsRoute :
    selectedResummationSemanticsContext
      |>.LargeLengthResummationRouteApplicableAt
        selectedResummationSemanticsModel.system
        selectedResummationSemanticsModel.momentum
        selectedResummationSemanticsModel.regime
        selectedResummationSemanticsModel.resummedDescription
        selectedResummationSemanticsModel.lowEnergyTarget := by
  apply setup_and_calculations_make_route_applicable
  · rfl
  · change
      (true && true && true) = true ∧
        (true && true) = true
    decide
  · intro _setup
    change (true && true && true && true) = true
    decide
  · intro _setup _required
    change (true && true && true && true) = true
    decide
  · intro _resummed
    change (true && true && true && true && true) = true
    decide

theorem selected_semantics_model_has_nonvacuous_large_length_resummation_route :
    selectedResummationSemanticsContext
      |>.EstablishedLargeScatteringLengthResummationAt
        selectedResummationSemanticsModel.system
        selectedResummationSemanticsModel.momentum
        selectedResummationSemanticsModel.regime
        selectedResummationSemanticsModel.resummedDescription
        selectedResummationSemanticsModel.lowEnergyTarget := by
  exact
    applicable_route_establishes_large_length_resummation
      selectedResummationSemanticsContext selectedResummationSemanticsRoute

/--
A complete large-length route and its recovered target do not manufacture a
paper-local derivation token.
-/
theorem
    completed_large_length_route_without_source_derivation_has_no_source_sensitive_reduction :
    (selectedResummationSemanticsContext
      |>.EstablishedLargeScatteringLengthResummationAt
        selectedResummationSemanticsModel.system
        selectedResummationSemanticsModel.momentum
        selectedResummationSemanticsModel.regime
        selectedResummationSemanticsModel.resummedDescription
        selectedResummationSemanticsModel.lowEnergyTarget) ∧
      (selectedResummationSemanticsModel
        |>.DirectLargeLengthResummationDerivationalReductionAt) ∧
        (selectedResummationSemanticsContext
          |>.LargeLengthResummationRouteApplicableAt
            selectedResummationSemanticsModel.system
            selectedResummationSemanticsModel.momentum
            selectedResummationSemanticsModel.regime
            selectedResummationSemanticsModel.resummedDescription
            selectedResummationSemanticsModel.lowEnergyTarget) ∧
          ¬(selectedResummationSemanticsModel
            |>.DirectSourceLargeLengthResummationDerivationalReductionAt
              () (fun _ : Unit => False)) := by
  have routeOnly :
      selectedResummationSemanticsModel
        |>.DirectLargeLengthResummationDerivationalReductionAt :=
    selectedResummationSemanticsContext
      |>.applicable_route_realizes_large_length_resummation_derivational_reduction
        selectedResummationSemanticsRoute
  refine
    ⟨selected_semantics_model_has_nonvacuous_large_length_resummation_route,
      routeOnly, selectedResummationSemanticsRoute, ?_⟩
  intro sourced
  exact sourced.1

/--
A completed route and ordinary structural explanation do not determine which
paper-local derivation supplied the resummation.
-/
theorem
    completed_large_length_route_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    (selectedResummationSemanticsContext
      |>.EstablishedLargeScatteringLengthResummationAt
        selectedResummationSemanticsModel.system
        selectedResummationSemanticsModel.momentum
        selectedResummationSemanticsModel.regime
        selectedResummationSemanticsModel.resummedDescription
        selectedResummationSemanticsModel.lowEnergyTarget) ∧
      (selectedResummationSemanticsContext
        |>.DirectStructuralLargeLengthResummationExplanationAt
          selectedResummationSemanticsModel) ∧
        ¬(selectedResummationSemanticsContext
          |>.DirectSourceStructuralLargeLengthResummationExplanationAt
            selectedResummationSemanticsModel () (fun _ : Unit => False)) := by
  have selectedRoute :
      selectedResummationSemanticsContext
        |>.SelectedLargeLengthResummationRouteApplicableAt
          selectedResummationSemanticsModel :=
    selectedResummationSemanticsRoute
  have ordinary :=
    selectedResummationSemanticsContext
      |>.selected_applicable_route_realizes_structural_large_length_resummation_explanation
        selectedResummationSemanticsModel selectedRoute
  refine
    ⟨selected_semantics_model_has_nonvacuous_large_length_resummation_route,
      ordinary, ?_⟩
  intro sourced
  exact
    selectedResummationSemanticsContext
      |>.source_structural_large_length_resummation_explanation_exposes_derivation
        selectedResummationSemanticsModel sourced

theorem
    selected_semantics_model_exhibits_nonvacuous_large_scattering_length_resummation :
    selectedResummationSemanticsModel
      |>.NonvacuousLargeScatteringLengthResummationAt :=
  selectedResummationSemanticsContext
    |>.established_resummation_and_selected_model_exhibit_nonvacuous_large_scattering_length_resummation
      rfl selected_semantics_model_has_nonvacuous_large_length_resummation_route

theorem all_five_selected_resummation_indices_are_semantically_active :
    let selected := selectedResummationSemanticsModel
    selected.validAt (selected.system, selected.momentum) selected.regime ∧
      ¬changedResummationSystemModel.validAt
        (changedResummationSystemModel.system,
          changedResummationSystemModel.momentum)
        changedResummationSystemModel.regime ∧
      selected.validAt (selected.system, selected.momentum) selected.regime ∧
      ¬changedResummationMomentumModel.validAt
        (changedResummationMomentumModel.system,
          changedResummationMomentumModel.momentum)
        changedResummationMomentumModel.regime ∧
      selected.largeTwoBodyScatteringLengthAt selected.system selected.regime ∧
      ¬changedResummationRegimeModel.largeTwoBodyScatteringLengthAt
        changedResummationRegimeModel.system
          changedResummationRegimeModel.regime ∧
      selected.allOrderTwoBodyResummationRequiredAt
        selected.resummedDescription selected.system selected.momentum
          selected.regime ∧
      ¬changedResummedDescriptionModel.allOrderTwoBodyResummationRequiredAt
        changedResummedDescriptionModel.resummedDescription
          changedResummedDescriptionModel.system
            changedResummedDescriptionModel.momentum
              changedResummedDescriptionModel.regime ∧
      selected.lowEnergyTargetRecoveredByAt
        selected.lowEnergyTarget selected.resummedDescription selected.system
          selected.momentum selected.regime ∧
      ¬changedLowEnergyTargetModel.lowEnergyTargetRecoveredByAt
        changedLowEnergyTargetModel.lowEnergyTarget
          changedLowEnergyTargetModel.resummedDescription
            changedLowEnergyTargetModel.system
              changedLowEnergyTargetModel.momentum
                changedLowEnergyTargetModel.regime := by
  dsimp
  simp [selectedResummationSemanticsModel,
    changedResummationSystemModel, changedResummationMomentumModel,
    changedResummationRegimeModel, changedResummedDescriptionModel,
    changedLowEnergyTargetModel, selectedResummationSemanticsContext,
    selectedModel, calculationModelAt]

theorem
    all_five_selected_resummation_indices_directly_change_nonvacuous_large_scattering_length_resummation :
    (selectedResummationSemanticsModel
        |>.NonvacuousLargeScatteringLengthResummationAt) ∧
      ¬(changedResummationSystemModel
        |>.NonvacuousLargeScatteringLengthResummationAt) ∧
        ¬(changedResummationMomentumModel
          |>.NonvacuousLargeScatteringLengthResummationAt) ∧
          ¬(changedResummationRegimeModel
            |>.NonvacuousLargeScatteringLengthResummationAt) ∧
            ¬(changedResummedDescriptionModel
              |>.NonvacuousLargeScatteringLengthResummationAt) ∧
              ¬(changedLowEnergyTargetModel
                |>.NonvacuousLargeScatteringLengthResummationAt) := by
  refine
    ⟨selected_semantics_model_exhibits_nonvacuous_large_scattering_length_resummation,
      ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [
      LargeScatteringLengthResummationCalculationModel.NonvacuousLargeScatteringLengthResummationAt,
      LargeScatteringLengthResummationCalculationModel.LargeLengthSetup,
      selectedResummationSemanticsModel, changedResummationSystemModel,
      changedResummationMomentumModel, changedResummationRegimeModel,
      changedResummedDescriptionModel, changedLowEnergyTargetModel,
      selectedResummationSemanticsContext, selectedModel, calculationModelAt]

theorem all_five_resummation_relation_families_change_selected_route_semantics :
    let selected := selectedResummationSemanticsModel
    selected.validAt (true, true) true ∧
      ¬changedResummationValidityModel.validAt (true, true) true ∧
      selected.largeTwoBodyScatteringLengthAt true true ∧
      ¬changedLargeLengthRelationModel.largeTwoBodyScatteringLengthAt
        true true ∧
      selected.allOrderTwoBodyResummationRequiredAt true true true true ∧
      ¬changedResummationRequirementModel.allOrderTwoBodyResummationRequiredAt
        true true true true ∧
      selected.resummedDescriptionObtainedAt true true true true ∧
      ¬changedResummedDescriptionRelationModel.resummedDescriptionObtainedAt
        true true true true ∧
      selected.lowEnergyTargetRecoveredByAt true true true true true ∧
      ¬changedLowEnergyRecoveryRelationModel.lowEnergyTargetRecoveredByAt
        true true true true true := by
  dsimp
  simp [selectedResummationSemanticsModel,
    changedResummationValidityModel, changedLargeLengthRelationModel,
    changedResummationRequirementModel,
    changedResummedDescriptionRelationModel,
    changedLowEnergyRecoveryRelationModel,
    selectedResummationSemanticsContext, selectedModel,
    calculationModelAt]

theorem
    all_five_resummation_relation_families_directly_change_nonvacuous_large_scattering_length_resummation :
    (selectedResummationSemanticsModel
        |>.NonvacuousLargeScatteringLengthResummationAt) ∧
      ¬(changedResummationValidityModel
        |>.NonvacuousLargeScatteringLengthResummationAt) ∧
        ¬(changedLargeLengthRelationModel
          |>.NonvacuousLargeScatteringLengthResummationAt) ∧
          ¬(changedResummationRequirementModel
            |>.NonvacuousLargeScatteringLengthResummationAt) ∧
            ¬(changedResummedDescriptionRelationModel
              |>.NonvacuousLargeScatteringLengthResummationAt) ∧
              ¬(changedLowEnergyRecoveryRelationModel
                |>.NonvacuousLargeScatteringLengthResummationAt) := by
  refine
    ⟨selected_semantics_model_exhibits_nonvacuous_large_scattering_length_resummation,
      ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [
      LargeScatteringLengthResummationCalculationModel.NonvacuousLargeScatteringLengthResummationAt,
      LargeScatteringLengthResummationCalculationModel.LargeLengthSetup,
      selectedResummationSemanticsModel, changedResummationValidityModel,
      changedLargeLengthRelationModel, changedResummationRequirementModel,
      changedResummedDescriptionRelationModel,
      changedLowEnergyRecoveryRelationModel,
      selectedResummationSemanticsContext, selectedModel, calculationModelAt]

theorem all_five_selected_resummation_indices_are_observable :
    (selectedResummationSemanticsContext
        |>.SelectedLargeScatteringLengthResummationSemanticsAt
          selectedResummationSemanticsModel) ∧
      ¬(selectedResummationSemanticsContext
        |>.SelectedLargeScatteringLengthResummationSemanticsAt
          changedResummationSystemModel) ∧
      ¬(selectedResummationSemanticsContext
        |>.SelectedLargeScatteringLengthResummationSemanticsAt
          changedResummationMomentumModel) ∧
      ¬(selectedResummationSemanticsContext
        |>.SelectedLargeScatteringLengthResummationSemanticsAt
          changedResummationRegimeModel) ∧
      ¬(selectedResummationSemanticsContext
        |>.SelectedLargeScatteringLengthResummationSemanticsAt
          changedResummedDescriptionModel) ∧
      ¬(selectedResummationSemanticsContext
        |>.SelectedLargeScatteringLengthResummationSemanticsAt
          changedLowEnergyTargetModel) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro retained
    have changed := congrArg (fun model => model.system) retained
    simp [changedResummationSystemModel,
      selectedResummationSemanticsModel,
      selectedResummationSemanticsContext, selectedModel,
      calculationModelAt] at changed
  · intro retained
    have changed := congrArg (fun model => model.momentum) retained
    simp [changedResummationMomentumModel,
      selectedResummationSemanticsModel,
      selectedResummationSemanticsContext, selectedModel,
      calculationModelAt] at changed
  · intro retained
    have changed := congrArg (fun model => model.regime) retained
    simp [changedResummationRegimeModel,
      selectedResummationSemanticsModel,
      selectedResummationSemanticsContext, selectedModel,
      calculationModelAt] at changed
  · intro retained
    have changed := congrArg (fun model => model.resummedDescription) retained
    simp [changedResummedDescriptionModel,
      selectedResummationSemanticsModel,
      selectedResummationSemanticsContext, selectedModel,
      calculationModelAt] at changed
  · intro retained
    have changed := congrArg (fun model => model.lowEnergyTarget) retained
    simp [changedLowEnergyTargetModel,
      selectedResummationSemanticsModel,
      selectedResummationSemanticsContext, selectedModel,
      calculationModelAt] at changed

theorem all_five_resummation_relation_families_are_observable :
    (¬(selectedResummationSemanticsContext
        |>.SelectedLargeScatteringLengthResummationSemanticsAt
          changedResummationValidityModel) ∧
      ¬(selectedResummationSemanticsContext
        |>.SelectedLargeScatteringLengthResummationSemanticsAt
          changedLargeLengthRelationModel) ∧
      ¬(selectedResummationSemanticsContext
        |>.SelectedLargeScatteringLengthResummationSemanticsAt
          changedResummationRequirementModel) ∧
      ¬(selectedResummationSemanticsContext
        |>.SelectedLargeScatteringLengthResummationSemanticsAt
          changedResummedDescriptionRelationModel) ∧
      ¬(selectedResummationSemanticsContext
        |>.SelectedLargeScatteringLengthResummationSemanticsAt
          changedLowEnergyRecoveryRelationModel)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro retained
    have changed :=
      congrArg (fun model => model.validAt (true, true) true) retained
    simp [changedResummationValidityModel,
      selectedResummationSemanticsModel,
      selectedResummationSemanticsContext, selectedModel,
      calculationModelAt] at changed
  · intro retained
    have changed :=
      congrArg
        (fun model => model.largeTwoBodyScatteringLengthAt true true)
        retained
    simp [changedLargeLengthRelationModel,
      selectedResummationSemanticsModel,
      selectedResummationSemanticsContext, selectedModel,
      calculationModelAt] at changed
  · intro retained
    have changed :=
      congrArg
        (fun model =>
          model.allOrderTwoBodyResummationRequiredAt
            true true true true)
        retained
    simp [changedResummationRequirementModel,
      selectedResummationSemanticsModel,
      selectedResummationSemanticsContext, selectedModel,
      calculationModelAt] at changed
  · intro retained
    have changed :=
      congrArg
        (fun model =>
          model.resummedDescriptionObtainedAt true true true true)
        retained
    simp [changedResummedDescriptionRelationModel,
      selectedResummationSemanticsModel,
      selectedResummationSemanticsContext, selectedModel,
      calculationModelAt] at changed
  · intro retained
    have changed :=
      congrArg
        (fun model =>
          model.lowEnergyTargetRecoveredByAt
            true true true true true)
        retained
    simp [changedLowEnergyRecoveryRelationModel,
      selectedResummationSemanticsModel,
      selectedResummationSemanticsContext, selectedModel,
      calculationModelAt] at changed

theorem selected_resummation_data_and_relations_are_not_semantically_inert :
    ((selectedResummationSemanticsContext
        |>.SelectedLargeScatteringLengthResummationSemanticsAt
          selectedResummationSemanticsModel) ∧
      ¬(selectedResummationSemanticsContext
        |>.SelectedLargeScatteringLengthResummationSemanticsAt
          changedResummationSystemModel) ∧
      ¬(selectedResummationSemanticsContext
        |>.SelectedLargeScatteringLengthResummationSemanticsAt
          changedResummationMomentumModel) ∧
      ¬(selectedResummationSemanticsContext
        |>.SelectedLargeScatteringLengthResummationSemanticsAt
          changedResummationRegimeModel) ∧
      ¬(selectedResummationSemanticsContext
        |>.SelectedLargeScatteringLengthResummationSemanticsAt
          changedResummedDescriptionModel) ∧
      ¬(selectedResummationSemanticsContext
        |>.SelectedLargeScatteringLengthResummationSemanticsAt
          changedLowEnergyTargetModel)) ∧
    ((¬(selectedResummationSemanticsContext
        |>.SelectedLargeScatteringLengthResummationSemanticsAt
          changedResummationValidityModel)) ∧
      (¬(selectedResummationSemanticsContext
        |>.SelectedLargeScatteringLengthResummationSemanticsAt
          changedLargeLengthRelationModel)) ∧
      (¬(selectedResummationSemanticsContext
        |>.SelectedLargeScatteringLengthResummationSemanticsAt
          changedResummationRequirementModel)) ∧
      (¬(selectedResummationSemanticsContext
        |>.SelectedLargeScatteringLengthResummationSemanticsAt
          changedResummedDescriptionRelationModel)) ∧
      ¬(selectedResummationSemanticsContext
        |>.SelectedLargeScatteringLengthResummationSemanticsAt
          changedLowEnergyRecoveryRelationModel)) :=
  ⟨all_five_selected_resummation_indices_are_observable,
    all_five_resummation_relation_families_are_observable⟩

inductive PhysicalLargeLengthSource where
  | kaplanSavageWise1998
  | bedaqueHammerVanKolck1998
deriving DecidableEq, Repr

inductive PhysicalLargeLengthSystem where
  | pionlessTwoNucleonSinglet
  | shortRangeTwoBoson
  | threeBosonExcludedControl
deriving DecidableEq, Repr

inductive PhysicalLargeLengthMomentum where
  | inverseScatteringLengthOnShell
  | ordinaryMinimalSubtractionWindow
  | ultravioletExcludedControl
deriving DecidableEq, Repr

inductive PhysicalLargeLengthRegime where
  | pionlessPDSLargeLength
  | shortRangeCutoffLargeLength
  | naturalMinimalSubtractionControl
  | independentlyAnalyzedThreeBodyExtension
deriving DecidableEq, Repr

inductive PhysicalLargeLengthDescription where
  | pdsBubbleChainAmplitude
  | auxiliaryDressedDibaryonPropagator
  | finiteBubbleTruncationControl
deriving DecidableEq, Repr

inductive PhysicalLargeLengthTarget where
  | unitarySingletSWaveAmplitude
  | leadingBosonicEffectiveRangeAmplitude
  | completeEffectiveRangeSeriesControl
deriving DecidableEq, Repr

inductive PhysicalLargeLengthRegulator where
  | powerDivergenceSubtraction
  | ultravioletMomentumCutoff
  | ordinaryMinimalSubtraction
deriving DecidableEq, Repr

inductive PhysicalLargeLengthSourceBridge where
  | pdsSubtractsFourAndThreeDimensionalPoles
  | pdsLoopRealPartContainsSubtractionScale
  | pdsLoopImaginaryPartContainsOnShellMomentum
  | bubbleDenominatorDependsOnRunningContactAndLoop
  | runningContactPreservesPhysicalScatteringAmplitude
  | ordinaryMinimalSubtractionRequiresMomentumBelowInverseLength
  | leadingContactIsResummedHigherContactsRemainPerturbative
  | dibaryonAuxiliaryScaleCancelsFromPhysicalAmplitude
  | dibaryonCouplingMatchesPhysicalScatteringLength
  | dibaryonSelfEnergyProducesComplexDressedDenominator
  | externalBosonLinesConvertPropagatorIntoAmplitude
  | finiteCutoffCorrectionsRemainSuppressedNotZero
  | onlyLeadingScatteringLengthEffectiveRangeTermIsRecovered
  | twoBodyResummationDoesNotAnalyzeThreeBodyCutoffSensitivity
  | leadingThreeBodyForceRequiresIndependentAsymptoticCalculation
deriving DecidableEq, Repr

inductive PhysicalLargeLengthInterpretiveClaim where
  | sourceQualifiedLeadingTwoBodyRecoveryEstablished
  | largeScatteringLengthSelectsOneUniqueRegulator
  | pdsPoleSubtractionEqualsFiniteMomentumCutoff
  | loopIntegralAloneDeterminesResummedAmplitude
  | finiteBubbleTruncationSufficesAtInverseScatteringLength
  | auxiliaryDibaryonPropagatorIsAlreadyScatteringAmplitude
  | auxiliaryDibaryonNormalizationIsPhysicallyObservable
  | finiteCutoffRecoveryIsExactlyRegulatorIndependent
  | twoBodyResummationAloneEstablishesThreeBodyCounterterm
  | leadingScatteringLengthRecoveryDeterminesAllEffectiveRangeTerms
deriving DecidableEq, Repr

structure PhysicalLargeLengthReadout where
  source : PhysicalLargeLengthSource
  regulator : PhysicalLargeLengthRegulator
  particleCount : Nat
  bosonicParticles : Bool
  nucleonMassValue : Real
  interactionRangeValue : Real
  scatteringLengthValue : Real
  inverseScatteringLengthValue : Real
  onShellMomentumValue : Real
  subtractionScaleValue : Real
  ultravioletCutoffValue : Real
  subtractedFourDimensionalPole : Bool
  subtractedThreeDimensionalPole : Bool
  ordinaryMinimalSubtractionUsed : Bool
  finiteCutoffRegularizationUsed : Bool
  pdsLoopRealValue : Real
  pdsLoopImaginaryValue : Real
  leadingContactValue : Real
  bubbleDenominatorRealValue : Real
  bubbleDenominatorImaginaryValue : Real
  bubbleAmplitudeRealValue : Real
  bubbleAmplitudeImaginaryValue : Real
  auxiliaryDibaryonScaleValue : Real
  dibaryonCouplingSquaredValue : Real
  dressedDibaryonInverseRealValue : Real
  dressedDibaryonInverseImaginaryValue : Real
  dressedDibaryonRealValue : Real
  dressedDibaryonImaginaryValue : Real
  externalLineAmplitudeRealValue : Real
  externalLineAmplitudeImaginaryValue : Real
  recoveredAmplitudeRealValue : Real
  recoveredAmplitudeImaginaryValue : Real
  finiteCutoffCorrectionValue : Real
  allLeadingInsertionsUnsuppressed : Bool
  higherContactsPerturbative : Bool
  leadingEffectiveRangeTermOnly : Bool
  exactSubtractionScaleIndependence : Bool
  onlySuppressedCutoffAccuracy : Bool
  threeBodyAsymptoticCalculationPerformed : Bool
  leadingThreeBodyCountertermRequired : Bool

noncomputable def physicalKSWPDSLargeLengthReadout :
    PhysicalLargeLengthReadout where
  source := .kaplanSavageWise1998
  regulator := .powerDivergenceSubtraction
  particleCount := 2
  bosonicParticles := false
  nucleonMassValue := 4 * Real.pi
  interactionRangeValue := 1
  scatteringLengthValue := 4
  inverseScatteringLengthValue := 1 / 4
  onShellMomentumValue := 1 / 4
  subtractionScaleValue := 1 / 2
  ultravioletCutoffValue := 0
  subtractedFourDimensionalPole := true
  subtractedThreeDimensionalPole := true
  ordinaryMinimalSubtractionUsed := false
  finiteCutoffRegularizationUsed := false
  pdsLoopRealValue := -1 / 2
  pdsLoopImaginaryValue := -1 / 4
  leadingContactValue := -4
  bubbleDenominatorRealValue := -1
  bubbleDenominatorImaginaryValue := -1
  bubbleAmplitudeRealValue := -2
  bubbleAmplitudeImaginaryValue := 2
  auxiliaryDibaryonScaleValue := 0
  dibaryonCouplingSquaredValue := 0
  dressedDibaryonInverseRealValue := 0
  dressedDibaryonInverseImaginaryValue := 0
  dressedDibaryonRealValue := 0
  dressedDibaryonImaginaryValue := 0
  externalLineAmplitudeRealValue := 0
  externalLineAmplitudeImaginaryValue := 0
  recoveredAmplitudeRealValue := -2
  recoveredAmplitudeImaginaryValue := 2
  finiteCutoffCorrectionValue := 0
  allLeadingInsertionsUnsuppressed := true
  higherContactsPerturbative := true
  leadingEffectiveRangeTermOnly := true
  exactSubtractionScaleIndependence := true
  onlySuppressedCutoffAccuracy := false
  threeBodyAsymptoticCalculationPerformed := false
  leadingThreeBodyCountertermRequired := false

noncomputable def physicalBHvKDressedDibaryonReadout :
    PhysicalLargeLengthReadout where
  source := .bedaqueHammerVanKolck1998
  regulator := .ultravioletMomentumCutoff
  particleCount := 2
  bosonicParticles := true
  nucleonMassValue := 4 * Real.pi
  interactionRangeValue := 1
  scatteringLengthValue := 4
  inverseScatteringLengthValue := 1 / 4
  onShellMomentumValue := 1 / 4
  subtractionScaleValue := 0
  ultravioletCutoffValue := 4
  subtractedFourDimensionalPole := false
  subtractedThreeDimensionalPole := false
  ordinaryMinimalSubtractionUsed := false
  finiteCutoffRegularizationUsed := true
  pdsLoopRealValue := 0
  pdsLoopImaginaryValue := 0
  leadingContactValue := 0
  bubbleDenominatorRealValue := 0
  bubbleDenominatorImaginaryValue := 0
  bubbleAmplitudeRealValue := 0
  bubbleAmplitudeImaginaryValue := 0
  auxiliaryDibaryonScaleValue := 1
  dibaryonCouplingSquaredValue := 4
  dressedDibaryonInverseRealValue := -1
  dressedDibaryonInverseImaginaryValue := -1
  dressedDibaryonRealValue := -1 / 2
  dressedDibaryonImaginaryValue := 1 / 2
  externalLineAmplitudeRealValue := -2
  externalLineAmplitudeImaginaryValue := 2
  recoveredAmplitudeRealValue := -2
  recoveredAmplitudeImaginaryValue := 2
  finiteCutoffCorrectionValue := 1 / 16
  allLeadingInsertionsUnsuppressed := true
  higherContactsPerturbative := true
  leadingEffectiveRangeTermOnly := true
  exactSubtractionScaleIndependence := false
  onlySuppressedCutoffAccuracy := true
  threeBodyAsymptoticCalculationPerformed := false
  leadingThreeBodyCountertermRequired := false

noncomputable def physicalLargeLengthReadoutAt :
    PhysicalLargeLengthSource → PhysicalLargeLengthReadout
  | .kaplanSavageWise1998 => physicalKSWPDSLargeLengthReadout
  | .bedaqueHammerVanKolck1998 => physicalBHvKDressedDibaryonReadout

def physicalLargeLengthSystemAt :
    PhysicalLargeLengthSource → PhysicalLargeLengthSystem
  | .kaplanSavageWise1998 => .pionlessTwoNucleonSinglet
  | .bedaqueHammerVanKolck1998 => .shortRangeTwoBoson

def physicalLargeLengthMomentumAt :
    PhysicalLargeLengthSource → PhysicalLargeLengthMomentum
  | .kaplanSavageWise1998 => .inverseScatteringLengthOnShell
  | .bedaqueHammerVanKolck1998 => .inverseScatteringLengthOnShell

def physicalLargeLengthRegimeAt :
    PhysicalLargeLengthSource → PhysicalLargeLengthRegime
  | .kaplanSavageWise1998 => .pionlessPDSLargeLength
  | .bedaqueHammerVanKolck1998 => .shortRangeCutoffLargeLength

def physicalLargeLengthDescriptionAt :
    PhysicalLargeLengthSource → PhysicalLargeLengthDescription
  | .kaplanSavageWise1998 => .pdsBubbleChainAmplitude
  | .bedaqueHammerVanKolck1998 => .auxiliaryDressedDibaryonPropagator

def physicalLargeLengthTargetAt :
    PhysicalLargeLengthSource → PhysicalLargeLengthTarget
  | .kaplanSavageWise1998 => .unitarySingletSWaveAmplitude
  | .bedaqueHammerVanKolck1998 => .leadingBosonicEffectiveRangeAmplitude

def PhysicalLargeLengthScaleSetupAt
    (readout : PhysicalLargeLengthReadout) : Prop :=
  0 < readout.nucleonMassValue ∧
    0 < readout.interactionRangeValue ∧
      readout.interactionRangeValue < readout.scatteringLengthValue ∧
        0 < readout.inverseScatteringLengthValue ∧
          readout.scatteringLengthValue *
              readout.inverseScatteringLengthValue = 1 ∧
            0 < readout.onShellMomentumValue ∧
              readout.onShellMomentumValue * readout.scatteringLengthValue = 1 ∧
                readout.onShellMomentumValue * readout.interactionRangeValue < 1 ∧
                  readout.allLeadingInsertionsUnsuppressed = true

def PhysicalLeadingScatteringLengthAmplitudeAt
    (readout : PhysicalLargeLengthReadout) : Prop :=
  readout.inverseScatteringLengthValue *
      readout.recoveredAmplitudeRealValue -
    readout.onShellMomentumValue *
      readout.recoveredAmplitudeImaginaryValue =
        -(4 * Real.pi / readout.nucleonMassValue) ∧
    readout.inverseScatteringLengthValue *
        readout.recoveredAmplitudeImaginaryValue +
      readout.onShellMomentumValue *
        readout.recoveredAmplitudeRealValue = 0 ∧
      readout.leadingEffectiveRangeTermOnly = true

def PhysicalPDSPoleSubtractionAt
    (readout : PhysicalLargeLengthReadout) : Prop :=
  readout.source = .kaplanSavageWise1998 ∧
    readout.regulator = .powerDivergenceSubtraction ∧
      readout.subtractedFourDimensionalPole = true ∧
        readout.subtractedThreeDimensionalPole = true ∧
          readout.ordinaryMinimalSubtractionUsed = false ∧
            readout.finiteCutoffRegularizationUsed = false

def PhysicalPDSBubbleChainAt
    (readout : PhysicalLargeLengthReadout) : Prop :=
  PhysicalLargeLengthScaleSetupAt readout ∧
    PhysicalPDSPoleSubtractionAt readout ∧
      readout.particleCount = 2 ∧
        readout.bosonicParticles = false ∧
          0 < readout.subtractionScaleValue ∧
            readout.pdsLoopRealValue =
              -(readout.nucleonMassValue / (4 * Real.pi)) *
                readout.subtractionScaleValue ∧
              readout.pdsLoopImaginaryValue =
                -(readout.nucleonMassValue / (4 * Real.pi)) *
                  readout.onShellMomentumValue ∧
                readout.leadingContactValue =
                  (4 * Real.pi / readout.nucleonMassValue) /
                    (-readout.subtractionScaleValue +
                      readout.inverseScatteringLengthValue) ∧
                  readout.bubbleDenominatorRealValue =
                    1 + readout.nucleonMassValue / (4 * Real.pi) *
                      readout.leadingContactValue *
                        readout.subtractionScaleValue ∧
                    readout.bubbleDenominatorImaginaryValue =
                      readout.nucleonMassValue / (4 * Real.pi) *
                        readout.leadingContactValue *
                          readout.onShellMomentumValue ∧
                      readout.bubbleDenominatorRealValue *
                          readout.bubbleAmplitudeRealValue -
                        readout.bubbleDenominatorImaginaryValue *
                          readout.bubbleAmplitudeImaginaryValue =
                            -readout.leadingContactValue ∧
                        readout.bubbleDenominatorRealValue *
                            readout.bubbleAmplitudeImaginaryValue +
                          readout.bubbleDenominatorImaginaryValue *
                            readout.bubbleAmplitudeRealValue = 0 ∧
                          readout.recoveredAmplitudeRealValue =
                            readout.bubbleAmplitudeRealValue ∧
                            readout.recoveredAmplitudeImaginaryValue =
                              readout.bubbleAmplitudeImaginaryValue ∧
                              readout.higherContactsPerturbative = true ∧
                                readout.exactSubtractionScaleIndependence = true ∧
                                  readout.onlySuppressedCutoffAccuracy = false ∧
                                    PhysicalLeadingScatteringLengthAmplitudeAt readout

def PhysicalDressedDibaryonAt
    (readout : PhysicalLargeLengthReadout) : Prop :=
  PhysicalLargeLengthScaleSetupAt readout ∧
    readout.source = .bedaqueHammerVanKolck1998 ∧
      readout.regulator = .ultravioletMomentumCutoff ∧
        readout.particleCount = 2 ∧
          readout.bosonicParticles = true ∧
            readout.finiteCutoffRegularizationUsed = true ∧
              readout.subtractedThreeDimensionalPole = false ∧
                0 < readout.ultravioletCutoffValue ∧
                  readout.onShellMomentumValue < readout.ultravioletCutoffValue ∧
                    0 < readout.auxiliaryDibaryonScaleValue ∧
                      0 < readout.dibaryonCouplingSquaredValue ∧
                        readout.dibaryonCouplingSquaredValue /
                            readout.auxiliaryDibaryonScaleValue =
                          (4 * Real.pi / readout.nucleonMassValue) *
                            readout.scatteringLengthValue ∧
                          readout.dressedDibaryonInverseRealValue =
                            -readout.auxiliaryDibaryonScaleValue ∧
                            readout.dressedDibaryonInverseImaginaryValue =
                              -(readout.nucleonMassValue *
                                  readout.dibaryonCouplingSquaredValue /
                                    (4 * Real.pi)) *
                                readout.onShellMomentumValue ∧
                              readout.dressedDibaryonInverseRealValue *
                                  readout.dressedDibaryonRealValue -
                                readout.dressedDibaryonInverseImaginaryValue *
                                  readout.dressedDibaryonImaginaryValue = 1 ∧
                                readout.dressedDibaryonInverseRealValue *
                                    readout.dressedDibaryonImaginaryValue +
                                  readout.dressedDibaryonInverseImaginaryValue *
                                    readout.dressedDibaryonRealValue = 0 ∧
                                  readout.externalLineAmplitudeRealValue =
                                    readout.dibaryonCouplingSquaredValue *
                                      readout.dressedDibaryonRealValue ∧
                                    readout.externalLineAmplitudeImaginaryValue =
                                      readout.dibaryonCouplingSquaredValue *
                                        readout.dressedDibaryonImaginaryValue ∧
                                      readout.recoveredAmplitudeRealValue =
                                        readout.externalLineAmplitudeRealValue ∧
                                        readout.recoveredAmplitudeImaginaryValue =
                                          readout.externalLineAmplitudeImaginaryValue ∧
                                          readout.finiteCutoffCorrectionValue =
                                            readout.onShellMomentumValue /
                                              readout.ultravioletCutoffValue ∧
                                            0 < readout.finiteCutoffCorrectionValue ∧
                                              readout.finiteCutoffCorrectionValue < 1 ∧
                                                readout.onlySuppressedCutoffAccuracy = true ∧
                                                  readout.exactSubtractionScaleIndependence =
                                                    false ∧
                                                    PhysicalLeadingScatteringLengthAmplitudeAt readout

def PhysicalOrdinaryMinimalSubtractionWindowAt
    (readout : PhysicalLargeLengthReadout) : Prop :=
  readout.ordinaryMinimalSubtractionUsed = true ∧
    0 < readout.onShellMomentumValue ∧
      readout.onShellMomentumValue * readout.scatteringLengthValue < 1

def PhysicalThreeBodyCountertermEstablishedAt
    (readout : PhysicalLargeLengthReadout) : Prop :=
  readout.threeBodyAsymptoticCalculationPerformed = true ∧
    readout.leadingThreeBodyCountertermRequired = true

def PhysicalSourceLargeLengthReadoutAt
    (source : PhysicalLargeLengthSource)
    (readout : PhysicalLargeLengthReadout) : Prop :=
  match source with
  | .kaplanSavageWise1998 => PhysicalPDSBubbleChainAt readout
  | .bedaqueHammerVanKolck1998 => PhysicalDressedDibaryonAt readout

noncomputable def physicalLargeLengthContextAt
    (source : PhysicalLargeLengthSource) :
    LargeScatteringLengthResummationContext
      PhysicalLargeLengthSystem PhysicalLargeLengthMomentum
        PhysicalLargeLengthRegime PhysicalLargeLengthDescription
          PhysicalLargeLengthTarget where
  selectedSystem := physicalLargeLengthSystemAt source
  selectedMomentum := physicalLargeLengthMomentumAt source
  selectedRegime := physicalLargeLengthRegimeAt source
  selectedResummedDescription := physicalLargeLengthDescriptionAt source
  selectedLowEnergyTarget := physicalLargeLengthTargetAt source
  validity :=
    { validAt := fun systemMomentum regime =>
        systemMomentum.1 = physicalLargeLengthSystemAt source ∧
          systemMomentum.2 = physicalLargeLengthMomentumAt source ∧
            regime = physicalLargeLengthRegimeAt source ∧
              PhysicalLargeLengthScaleSetupAt
                (physicalLargeLengthReadoutAt source) }
  largeTwoBodyScatteringLengthAt := fun system regime =>
    system = physicalLargeLengthSystemAt source ∧
      regime = physicalLargeLengthRegimeAt source ∧
        (physicalLargeLengthReadoutAt source).interactionRangeValue <
          (physicalLargeLengthReadoutAt source).scatteringLengthValue
  allOrderTwoBodyResummationRequiredAt :=
    fun description system momentum regime =>
      description = physicalLargeLengthDescriptionAt source ∧
        system = physicalLargeLengthSystemAt source ∧
          momentum = physicalLargeLengthMomentumAt source ∧
            regime = physicalLargeLengthRegimeAt source ∧
              (physicalLargeLengthReadoutAt source).allLeadingInsertionsUnsuppressed =
                true
  resummedDescriptionObtainedAt :=
    fun description system momentum regime =>
      description = physicalLargeLengthDescriptionAt source ∧
        system = physicalLargeLengthSystemAt source ∧
          momentum = physicalLargeLengthMomentumAt source ∧
            regime = physicalLargeLengthRegimeAt source ∧
              PhysicalSourceLargeLengthReadoutAt source
                (physicalLargeLengthReadoutAt source)
  lowEnergyTargetRecoveredByAt :=
    fun target description system momentum regime =>
      target = physicalLargeLengthTargetAt source ∧
        description = physicalLargeLengthDescriptionAt source ∧
          system = physicalLargeLengthSystemAt source ∧
            momentum = physicalLargeLengthMomentumAt source ∧
              regime = physicalLargeLengthRegimeAt source ∧
                PhysicalLeadingScatteringLengthAmplitudeAt
                  (physicalLargeLengthReadoutAt source)

noncomputable def physicalKSWLargeLengthContext :=
  physicalLargeLengthContextAt .kaplanSavageWise1998

noncomputable def physicalBHvKLargeLengthContext :=
  physicalLargeLengthContextAt .bedaqueHammerVanKolck1998

noncomputable def physicalLargeLengthModelAt
    (source : PhysicalLargeLengthSource) :
    LargeScatteringLengthResummationCalculationModel
      PhysicalLargeLengthSystem PhysicalLargeLengthMomentum
        PhysicalLargeLengthRegime PhysicalLargeLengthDescription
          PhysicalLargeLengthTarget :=
  (physicalLargeLengthContextAt source).selectedModel

noncomputable def physicalKSWLargeLengthModel :=
  physicalLargeLengthModelAt .kaplanSavageWise1998

noncomputable def physicalBHvKLargeLengthModel :=
  physicalLargeLengthModelAt .bedaqueHammerVanKolck1998

def PhysicalSourceLargeLengthResummationAt
    (source : PhysicalLargeLengthSource)
    (readout : PhysicalLargeLengthReadout)
    (model : LargeScatteringLengthResummationCalculationModel
      PhysicalLargeLengthSystem PhysicalLargeLengthMomentum
        PhysicalLargeLengthRegime PhysicalLargeLengthDescription
          PhysicalLargeLengthTarget) : Prop :=
  model.system = physicalLargeLengthSystemAt source ∧
    model.regime = physicalLargeLengthRegimeAt source ∧
      model.resummedDescription = physicalLargeLengthDescriptionAt source ∧
        model.lowEnergyTarget = physicalLargeLengthTargetAt source ∧
          PhysicalSourceLargeLengthReadoutAt source readout ∧
            model.NonvacuousLargeScatteringLengthResummationAt

def physicalLargeLengthSourceBridges :
    PhysicalLargeLengthSource → List PhysicalLargeLengthSourceBridge
  | .kaplanSavageWise1998 =>
      [.pdsSubtractsFourAndThreeDimensionalPoles,
        .pdsLoopRealPartContainsSubtractionScale,
        .pdsLoopImaginaryPartContainsOnShellMomentum,
        .bubbleDenominatorDependsOnRunningContactAndLoop,
        .runningContactPreservesPhysicalScatteringAmplitude,
        .ordinaryMinimalSubtractionRequiresMomentumBelowInverseLength,
        .leadingContactIsResummedHigherContactsRemainPerturbative,
        .onlyLeadingScatteringLengthEffectiveRangeTermIsRecovered,
        .twoBodyResummationDoesNotAnalyzeThreeBodyCutoffSensitivity]
  | .bedaqueHammerVanKolck1998 =>
      [.dibaryonAuxiliaryScaleCancelsFromPhysicalAmplitude,
        .dibaryonCouplingMatchesPhysicalScatteringLength,
        .dibaryonSelfEnergyProducesComplexDressedDenominator,
        .externalBosonLinesConvertPropagatorIntoAmplitude,
        .finiteCutoffCorrectionsRemainSuppressedNotZero,
        .onlyLeadingScatteringLengthEffectiveRangeTermIsRecovered,
        .twoBodyResummationDoesNotAnalyzeThreeBodyCutoffSensitivity,
        .leadingThreeBodyForceRequiresIndependentAsymptoticCalculation]

def physicalLargeLengthSourceBridgeAt
    (source : PhysicalLargeLengthSource)
    (bridge : PhysicalLargeLengthSourceBridge) : Prop :=
  bridge ∈ physicalLargeLengthSourceBridges source

def physicalLargeLengthInterpretationPossibility :
    PossibilityStatusContext
      PhysicalLargeLengthInterpretiveClaim PhysicalLargeLengthSource where
  consideredPossibleAt := fun claim source =>
    (claim = .largeScatteringLengthSelectsOneUniqueRegulator ∧
        source = .kaplanSavageWise1998) ∨
      (claim = .pdsPoleSubtractionEqualsFiniteMomentumCutoff ∧
          source = .kaplanSavageWise1998) ∨
        (claim = .loopIntegralAloneDeterminesResummedAmplitude ∧
            source = .kaplanSavageWise1998) ∨
          (claim = .finiteBubbleTruncationSufficesAtInverseScatteringLength ∧
              source = .kaplanSavageWise1998) ∨
            (claim = .auxiliaryDibaryonPropagatorIsAlreadyScatteringAmplitude ∧
                source = .bedaqueHammerVanKolck1998) ∨
              (claim = .auxiliaryDibaryonNormalizationIsPhysicallyObservable ∧
                  source = .bedaqueHammerVanKolck1998) ∨
                (claim = .finiteCutoffRecoveryIsExactlyRegulatorIndependent ∧
                    source = .bedaqueHammerVanKolck1998) ∨
                  (claim = .twoBodyResummationAloneEstablishesThreeBodyCounterterm ∧
                      source = .bedaqueHammerVanKolck1998) ∨
                    (claim =
                        .leadingScatteringLengthRecoveryDeterminesAllEffectiveRangeTerms ∧
                      source = .bedaqueHammerVanKolck1998)

def physicalLargeLengthInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalLargeLengthInterpretiveClaim PhysicalLargeLengthSource where
  establishedAt := fun claim _source =>
    claim = .sourceQualifiedLeadingTwoBodyRecoveryEstablished

theorem physical_ksw_pds_bubble_resummation_is_nonvacuous :
    PhysicalSourceLargeLengthResummationAt .kaplanSavageWise1998
      physicalKSWPDSLargeLengthReadout physicalKSWLargeLengthModel := by
  norm_num [PhysicalSourceLargeLengthResummationAt,
    LargeScatteringLengthResummationCalculationModel.NonvacuousLargeScatteringLengthResummationAt,
    LargeScatteringLengthResummationCalculationModel.LargeLengthSetup,
    physicalKSWLargeLengthModel, physicalLargeLengthModelAt,
    LargeScatteringLengthResummationContext.selectedModel,
    LargeScatteringLengthResummationContext.calculationModelAt,
    physicalLargeLengthContextAt, physicalLargeLengthSystemAt,
    physicalLargeLengthMomentumAt, physicalLargeLengthRegimeAt,
    physicalLargeLengthDescriptionAt, physicalLargeLengthTargetAt,
    physicalLargeLengthReadoutAt, PhysicalSourceLargeLengthReadoutAt,
    PhysicalPDSBubbleChainAt, PhysicalLargeLengthScaleSetupAt,
    PhysicalPDSPoleSubtractionAt, PhysicalLeadingScatteringLengthAmplitudeAt,
    physicalKSWPDSLargeLengthReadout, Real.pi_pos, Real.pi_ne_zero]
  refine ⟨rfl, ?_, ?_⟩
  · change (2 : Real) + 2 = 4
    norm_num
  · change (-2 : Real) + 2 = 0
    norm_num

theorem physical_bhvk_dressed_dibaryon_resummation_is_nonvacuous :
    PhysicalSourceLargeLengthResummationAt .bedaqueHammerVanKolck1998
      physicalBHvKDressedDibaryonReadout physicalBHvKLargeLengthModel := by
  norm_num [PhysicalSourceLargeLengthResummationAt,
    LargeScatteringLengthResummationCalculationModel.NonvacuousLargeScatteringLengthResummationAt,
    LargeScatteringLengthResummationCalculationModel.LargeLengthSetup,
    physicalBHvKLargeLengthModel, physicalLargeLengthModelAt,
    LargeScatteringLengthResummationContext.selectedModel,
    LargeScatteringLengthResummationContext.calculationModelAt,
    physicalLargeLengthContextAt, physicalLargeLengthSystemAt,
    physicalLargeLengthMomentumAt, physicalLargeLengthRegimeAt,
    physicalLargeLengthDescriptionAt, physicalLargeLengthTargetAt,
    physicalLargeLengthReadoutAt, PhysicalSourceLargeLengthReadoutAt,
    PhysicalDressedDibaryonAt, PhysicalLargeLengthScaleSetupAt,
    PhysicalLeadingScatteringLengthAmplitudeAt,
    physicalBHvKDressedDibaryonReadout, Real.pi_pos, Real.pi_ne_zero]
  exact ⟨rfl, rfl⟩

noncomputable def physicalKSWAlternativeSubtractionScale :=
  { physicalKSWPDSLargeLengthReadout with
    subtractionScaleValue := 3 / 4
    pdsLoopRealValue := -3 / 4
    leadingContactValue := -2
    bubbleDenominatorRealValue := -1 / 2
    bubbleDenominatorImaginaryValue := -1 / 2 }

noncomputable def physicalKSWMissingThreeDimensionalPole :=
  { physicalKSWPDSLargeLengthReadout with
    subtractedThreeDimensionalPole := false }

noncomputable def physicalKSWWrongPDSLoopSign :=
  { physicalKSWPDSLargeLengthReadout with pdsLoopRealValue := 1 / 2 }

noncomputable def physicalKSWWrongBubbleDenominator :=
  { physicalKSWPDSLargeLengthReadout with
    bubbleDenominatorImaginaryValue := 1 }

noncomputable def physicalKSWFiniteBubbleTruncation :=
  { physicalKSWPDSLargeLengthReadout with
    allLeadingInsertionsUnsuppressed := false }

noncomputable def physicalKSWOrdinaryMinimalSubtractionAtLargeMomentum :=
  { physicalKSWPDSLargeLengthReadout with
    ordinaryMinimalSubtractionUsed := true
    subtractedThreeDimensionalPole := false }

noncomputable def physicalKSWOrdinaryMinimalSubtractionWindow :=
  { physicalKSWOrdinaryMinimalSubtractionAtLargeMomentum with
    onShellMomentumValue := 1 / 8 }

noncomputable def physicalBHvKAlternativeAuxiliaryNormalization :=
  { physicalBHvKDressedDibaryonReadout with
    auxiliaryDibaryonScaleValue := 2
    dibaryonCouplingSquaredValue := 8
    dressedDibaryonInverseRealValue := -2
    dressedDibaryonInverseImaginaryValue := -2
    dressedDibaryonRealValue := -1 / 4
    dressedDibaryonImaginaryValue := 1 / 4 }

noncomputable def physicalBHvKWrongDibaryonCoupling :=
  { physicalBHvKDressedDibaryonReadout with
    dibaryonCouplingSquaredValue := 2 }

noncomputable def physicalBHvKWrongDressedInverseSign :=
  { physicalBHvKDressedDibaryonReadout with
    dressedDibaryonInverseRealValue := 1 }

noncomputable def physicalBHvKPropagatorWithoutExternalLines :=
  { physicalBHvKDressedDibaryonReadout with
    externalLineAmplitudeRealValue := -1 / 2
    externalLineAmplitudeImaginaryValue := 1 / 2 }

noncomputable def physicalBHvKMissingCutoffCorrection :=
  { physicalBHvKDressedDibaryonReadout with
    finiteCutoffCorrectionValue := 0 }

noncomputable def physicalBHvKClaimedExactFiniteCutoffRecovery :=
  { physicalBHvKDressedDibaryonReadout with
    exactSubtractionScaleIndependence := true
    onlySuppressedCutoffAccuracy := false }

noncomputable def physicalBHvKWithIndependentThreeBodyForce :=
  { physicalBHvKDressedDibaryonReadout with
    threeBodyAsymptoticCalculationPerformed := true
    leadingThreeBodyCountertermRequired := true }

noncomputable def physicalBHvKThreeBodyForceWithoutAnalysis :=
  { physicalBHvKDressedDibaryonReadout with
    leadingThreeBodyCountertermRequired := true }

theorem ksw_pds_poles_loop_bubble_running_and_ms_window_are_independent :
    PhysicalPDSBubbleChainAt physicalKSWPDSLargeLengthReadout ∧
      PhysicalPDSBubbleChainAt physicalKSWAlternativeSubtractionScale ∧
        physicalKSWPDSLargeLengthReadout.leadingContactValue ≠
            physicalKSWAlternativeSubtractionScale.leadingContactValue ∧
          physicalKSWPDSLargeLengthReadout.recoveredAmplitudeRealValue =
              physicalKSWAlternativeSubtractionScale.recoveredAmplitudeRealValue ∧
            physicalKSWPDSLargeLengthReadout.recoveredAmplitudeImaginaryValue =
                physicalKSWAlternativeSubtractionScale.recoveredAmplitudeImaginaryValue ∧
              ¬PhysicalPDSBubbleChainAt
                  physicalKSWMissingThreeDimensionalPole ∧
                ¬PhysicalPDSBubbleChainAt physicalKSWWrongPDSLoopSign ∧
                  ¬PhysicalPDSBubbleChainAt physicalKSWWrongBubbleDenominator ∧
                    ¬PhysicalPDSBubbleChainAt physicalKSWFiniteBubbleTruncation ∧
                      ¬PhysicalOrdinaryMinimalSubtractionWindowAt
                          physicalKSWOrdinaryMinimalSubtractionAtLargeMomentum ∧
                        PhysicalOrdinaryMinimalSubtractionWindowAt
                          physicalKSWOrdinaryMinimalSubtractionWindow := by
  norm_num [PhysicalPDSBubbleChainAt, PhysicalLargeLengthScaleSetupAt,
    PhysicalPDSPoleSubtractionAt, PhysicalLeadingScatteringLengthAmplitudeAt,
    PhysicalOrdinaryMinimalSubtractionWindowAt,
    physicalKSWPDSLargeLengthReadout,
    physicalKSWAlternativeSubtractionScale,
    physicalKSWMissingThreeDimensionalPole,
    physicalKSWWrongPDSLoopSign,
    physicalKSWWrongBubbleDenominator,
    physicalKSWFiniteBubbleTruncation,
    physicalKSWOrdinaryMinimalSubtractionAtLargeMomentum,
    physicalKSWOrdinaryMinimalSubtractionWindow,
    Real.pi_pos, Real.pi_ne_zero]
  refine ⟨⟨rfl, ?_, ?_⟩, rfl, ?_, ?_⟩
  · change (2 : Real) + 2 = 4
    norm_num
  · change (-2 : Real) + 2 = 0
    norm_num
  · change (1 : Real) + 1 = 2
    norm_num
  · change (-1 : Real) + 1 = 0
    norm_num

theorem bhvk_dibaryon_normalization_dressing_external_lines_and_cutoff_accuracy_are_independent :
    PhysicalDressedDibaryonAt physicalBHvKDressedDibaryonReadout ∧
      PhysicalDressedDibaryonAt physicalBHvKAlternativeAuxiliaryNormalization ∧
        physicalBHvKDressedDibaryonReadout.auxiliaryDibaryonScaleValue ≠
            physicalBHvKAlternativeAuxiliaryNormalization.auxiliaryDibaryonScaleValue ∧
          physicalBHvKDressedDibaryonReadout.dressedDibaryonRealValue ≠
              physicalBHvKAlternativeAuxiliaryNormalization.dressedDibaryonRealValue ∧
            physicalBHvKDressedDibaryonReadout.externalLineAmplitudeRealValue =
                physicalBHvKAlternativeAuxiliaryNormalization.externalLineAmplitudeRealValue ∧
              physicalBHvKDressedDibaryonReadout.externalLineAmplitudeImaginaryValue =
                  physicalBHvKAlternativeAuxiliaryNormalization.externalLineAmplitudeImaginaryValue ∧
                ¬PhysicalDressedDibaryonAt physicalBHvKWrongDibaryonCoupling ∧
                  ¬PhysicalDressedDibaryonAt physicalBHvKWrongDressedInverseSign ∧
                    ¬PhysicalDressedDibaryonAt
                        physicalBHvKPropagatorWithoutExternalLines ∧
                      ¬PhysicalDressedDibaryonAt
                          physicalBHvKMissingCutoffCorrection ∧
                        ¬PhysicalDressedDibaryonAt
                          physicalBHvKClaimedExactFiniteCutoffRecovery := by
  norm_num [PhysicalDressedDibaryonAt,
    PhysicalLargeLengthScaleSetupAt,
    PhysicalLeadingScatteringLengthAmplitudeAt,
    physicalBHvKDressedDibaryonReadout,
    physicalBHvKAlternativeAuxiliaryNormalization,
    physicalBHvKWrongDibaryonCoupling,
    physicalBHvKWrongDressedInverseSign,
    physicalBHvKPropagatorWithoutExternalLines,
    physicalBHvKMissingCutoffCorrection,
    physicalBHvKClaimedExactFiniteCutoffRecovery,
    Real.pi_pos, Real.pi_ne_zero]
  repeat' constructor

theorem two_body_resummation_does_not_determine_three_body_counterterm :
    PhysicalDressedDibaryonAt physicalBHvKDressedDibaryonReadout ∧
      ¬PhysicalThreeBodyCountertermEstablishedAt
          physicalBHvKDressedDibaryonReadout ∧
        PhysicalDressedDibaryonAt
            physicalBHvKWithIndependentThreeBodyForce ∧
          PhysicalThreeBodyCountertermEstablishedAt
              physicalBHvKWithIndependentThreeBodyForce ∧
            PhysicalDressedDibaryonAt
                physicalBHvKThreeBodyForceWithoutAnalysis ∧
              ¬PhysicalThreeBodyCountertermEstablishedAt
                  physicalBHvKThreeBodyForceWithoutAnalysis := by
  norm_num [PhysicalDressedDibaryonAt,
    PhysicalLargeLengthScaleSetupAt,
    PhysicalLeadingScatteringLengthAmplitudeAt,
    PhysicalThreeBodyCountertermEstablishedAt,
    physicalBHvKDressedDibaryonReadout,
    physicalBHvKWithIndependentThreeBodyForce,
    physicalBHvKThreeBodyForceWithoutAnalysis,
    Real.pi_pos, Real.pi_ne_zero]
  exact ⟨rfl, rfl⟩

theorem nuclear_large_length_source_overclaims_remain_epistemically_open :
    physicalLargeLengthInterpretationPossibility.TentativeAt
        physicalLargeLengthInterpretationEstablishment
          .largeScatteringLengthSelectsOneUniqueRegulator
            .kaplanSavageWise1998 ∧
      physicalLargeLengthInterpretationPossibility.TentativeAt
          physicalLargeLengthInterpretationEstablishment
            .pdsPoleSubtractionEqualsFiniteMomentumCutoff
              .kaplanSavageWise1998 ∧
        physicalLargeLengthInterpretationPossibility.TentativeAt
            physicalLargeLengthInterpretationEstablishment
              .loopIntegralAloneDeterminesResummedAmplitude
                .kaplanSavageWise1998 ∧
          physicalLargeLengthInterpretationPossibility.TentativeAt
              physicalLargeLengthInterpretationEstablishment
                .finiteBubbleTruncationSufficesAtInverseScatteringLength
                  .kaplanSavageWise1998 ∧
            physicalLargeLengthInterpretationPossibility.TentativeAt
                physicalLargeLengthInterpretationEstablishment
                  .auxiliaryDibaryonPropagatorIsAlreadyScatteringAmplitude
                    .bedaqueHammerVanKolck1998 ∧
              physicalLargeLengthInterpretationPossibility.TentativeAt
                  physicalLargeLengthInterpretationEstablishment
                    .auxiliaryDibaryonNormalizationIsPhysicallyObservable
                      .bedaqueHammerVanKolck1998 ∧
                physicalLargeLengthInterpretationPossibility.TentativeAt
                    physicalLargeLengthInterpretationEstablishment
                      .finiteCutoffRecoveryIsExactlyRegulatorIndependent
                        .bedaqueHammerVanKolck1998 ∧
                  physicalLargeLengthInterpretationPossibility.TentativeAt
                      physicalLargeLengthInterpretationEstablishment
                        .twoBodyResummationAloneEstablishesThreeBodyCounterterm
                          .bedaqueHammerVanKolck1998 ∧
                    physicalLargeLengthInterpretationPossibility.TentativeAt
                        physicalLargeLengthInterpretationEstablishment
                          .leadingScatteringLengthRecoveryDeterminesAllEffectiveRangeTerms
                            .bedaqueHammerVanKolck1998 := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalLargeLengthInterpretationPossibility,
    physicalLargeLengthInterpretationEstablishment]

theorem nuclear_large_length_resummation_distinguishes_pds_bubbles_dressed_dibaryons_running_contacts_and_three_body_scope :
    PhysicalSourceLargeLengthResummationAt .kaplanSavageWise1998
        physicalKSWPDSLargeLengthReadout physicalKSWLargeLengthModel ∧
      PhysicalSourceLargeLengthResummationAt .bedaqueHammerVanKolck1998
          physicalBHvKDressedDibaryonReadout physicalBHvKLargeLengthModel ∧
        physicalKSWLargeLengthModel.system ≠ physicalBHvKLargeLengthModel.system ∧
          physicalKSWLargeLengthModel.resummedDescription ≠
              physicalBHvKLargeLengthModel.resummedDescription ∧
            physicalKSWPDSLargeLengthReadout.regulator ≠
                physicalBHvKDressedDibaryonReadout.regulator ∧
              physicalKSWPDSLargeLengthReadout.recoveredAmplitudeRealValue =
                  physicalBHvKDressedDibaryonReadout.recoveredAmplitudeRealValue ∧
                physicalKSWPDSLargeLengthReadout.recoveredAmplitudeImaginaryValue =
                    physicalBHvKDressedDibaryonReadout.recoveredAmplitudeImaginaryValue ∧
                  physicalLargeLengthSourceBridgeAt .kaplanSavageWise1998
                      .pdsSubtractsFourAndThreeDimensionalPoles ∧
                    ¬physicalLargeLengthSourceBridgeAt
                        .bedaqueHammerVanKolck1998
                          .pdsSubtractsFourAndThreeDimensionalPoles ∧
                      physicalLargeLengthSourceBridgeAt
                          .bedaqueHammerVanKolck1998
                            .dibaryonAuxiliaryScaleCancelsFromPhysicalAmplitude ∧
                        ¬physicalLargeLengthSourceBridgeAt
                            .kaplanSavageWise1998
                              .dibaryonAuxiliaryScaleCancelsFromPhysicalAmplitude ∧
                          physicalLargeLengthSourceBridgeAt
                              .bedaqueHammerVanKolck1998
                                .leadingThreeBodyForceRequiresIndependentAsymptoticCalculation := by
  refine ⟨physical_ksw_pds_bubble_resummation_is_nonvacuous,
    physical_bhvk_dressed_dibaryon_resummation_is_nonvacuous, ?_⟩
  simp [physicalKSWLargeLengthModel, physicalBHvKLargeLengthModel,
    physicalLargeLengthModelAt,
    LargeScatteringLengthResummationContext.selectedModel,
    LargeScatteringLengthResummationContext.calculationModelAt,
    physicalLargeLengthContextAt, physicalLargeLengthSystemAt,
    physicalLargeLengthMomentumAt, physicalLargeLengthRegimeAt,
    physicalLargeLengthDescriptionAt, physicalLargeLengthTargetAt,
    physicalKSWPDSLargeLengthReadout, physicalBHvKDressedDibaryonReadout,
    physicalLargeLengthSourceBridgeAt, physicalLargeLengthSourceBridges]

end Countermodels

end LargeScatteringLengthResummationContext

end PhysicsLogic.Framework
