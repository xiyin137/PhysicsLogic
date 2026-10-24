import PhysicsLogic.Framework.ResonantTransitionSpectroscopy
import PhysicsLogic.Framework.GuidedDensityEquivariance
import PhysicsLogic.Framework.SpinOrbitShellClosure
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Tactic

/-!
An independent specialization of Ramsey 1950, pp. 695-698, equations
(4)-(6), (12), (14), and (19). The two pulse regions are exactly resonant,
with unit length and coupling pi/4 in the selected speed units. The free
region may have a different splitting: phaseScale is lambda*L/2.

Each positive-speed molecule evolves coherently. The beam average is an
actual integral with the original 2*v^3*exp(-v^2) weight, not a single
mean-speed molecule or a superposition of independent trials. This client
does not establish the far-off-resonance averaging approximation, numerical
linewidths, or exact laboratory dynamics for a linearly oscillating drive.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace PhysicsLogicConsumer.AMOSpectroscopy

open PhysicsLogic.Framework.CoherentTwoState
open MeasureTheory Set Filter Matrix
open scoped BigOperators

def pulseDuration (speed : Real) : Real := 1 / speed

def molecularOperator (speed phaseScale : Real) : Operator :=
  pulseFreePulseMatrix 1 0 (Real.pi / 4 / speed) (phaseScale / speed)

def outgoingState (speed phaseScale : Real) : StateVector :=
  (molecularOperator speed phaseScale).mulVec lowerState

def moleculeProbability (speed phaseScale : Real) : Real :=
  transitionProbability (outgoingState speed phaseScale)

theorem molecule_probability_formula (speed phaseScale : Real) :
    moleculeProbability speed phaseScale =
      Real.sin (Real.pi / 2 / speed) ^ 2 * Real.cos (phaseScale / speed) ^ 2 := by
  unfold moleculeProbability outgoingState molecularOperator
  rw [pulse_free_pulse_transition_probability]
  have doubled : Real.pi / 2 / speed = 2 * (Real.pi / 4 / speed) := by ring
  rw [doubled, Real.sin_two_mul]
  ring

theorem molecular_transition (speed phaseScale : Real) :
    NonvacuousCoherentTransitionAt (molecularOperator speed phaseScale) lowerState
      (outgoingState speed phaseScale) (moleculeProbability speed phaseScale) := by
  have evolution := pulse_free_pulse_realizes_coherent_transition
    1 0 (Real.pi / 4 / speed) (phaseScale / speed) (by norm_num)
  exact ⟨evolution.1, evolution.2.1, rfl, rfl⟩

theorem molecule_is_normalized (speed phaseScale : Real) :
    NormalizedAt (outgoingState speed phaseScale) :=
  nonvacuous_transition_has_normalized_final_state _ _ _ _
    (molecular_transition speed phaseScale)

theorem molecule_probability_is_admissible (speed phaseScale : Real) :
    0 ≤ moleculeProbability speed phaseScale ∧ moleculeProbability speed phaseScale ≤ 1 :=
  nonvacuous_transition_probability_is_admissible _ _ _ _
    (molecular_transition speed phaseScale)

theorem pulse_segment_solves_dynamics (initial : StateVector) :
    SolvesSchrodingerAt (rotatingGenerator 1 0 (Real.pi / 2))
      (fun time => (pulseMatrix 1 0 ((Real.pi / 2) * time / 2)).mulVec initial) :=
  pulse_solves_schrodinger 1 0 (Real.pi / 2) (by norm_num) initial

theorem positive_speed_has_physical_transit (speed phaseScale : Real) (positive : 0 < speed) :
    0 < pulseDuration speed ∧
      Real.pi / 4 / speed = (Real.pi / 2) * pulseDuration speed / 2 ∧
      NonvacuousCoherentTransitionAt (molecularOperator speed phaseScale) lowerState
        (outgoingState speed phaseScale) (moleculeProbability speed phaseScale) := by
  refine ⟨one_div_pos.mpr positive, ?_, molecular_transition speed phaseScale⟩
  unfold pulseDuration
  ring

theorem selected_speed_inverts : moleculeProbability 1 0 = 1 := by
  norm_num [molecule_probability_formula]

theorem half_speed_returns : moleculeProbability (1 / 2) 0 = 0 := by
  norm_num [molecule_probability_formula, div_div]

theorem free_phase_changes_recombined_probability :
    moleculeProbability 1 0 = 1 ∧ moleculeProbability 1 (Real.pi / 2) = 0 := by
  exact ⟨selected_speed_inverts, by norm_num [molecule_probability_formula]⟩

theorem no_drive_preserves_populations (angle : Real) (state : StateVector) :
    transitionProbability ((freeMatrix angle).mulVec state) = transitionProbability state := by
  simp [transitionProbability, freeMatrix, su2Matrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Complex.normSq_mul, phase_norm_squared]

/-- No transverse drive does not make the free interval unobservable. -/
theorem drive_free_evolution_is_visible_after_recombination :
    (∀ angle state, transitionProbability ((freeMatrix angle).mulVec state) =
      transitionProbability state) ∧
    moleculeProbability 1 0 ≠ moleculeProbability 1 (Real.pi / 2) := by
  exact ⟨no_drive_preserves_populations, by
    rw [free_phase_changes_recombined_probability.1,
      free_phase_changes_recombined_probability.2]
    norm_num⟩

theorem arbitrarily_large_phase_need_not_dephase_a_molecule (bound : Real) :
    ∃ phaseScale : Real, bound < phaseScale ∧
      moleculeProbability 1 phaseScale = 1 ∧ moleculeProbability 1 phaseScale ≠ 1 / 2 := by
  obtain ⟨n, large⟩ := exists_nat_gt (bound / (2 * Real.pi))
  refine ⟨n * (2 * Real.pi), (div_lt_iff₀ (by positivity)).mp large, ?_, ?_⟩ <;>
    norm_num [molecule_probability_formula, Real.cos_nat_mul_two_pi]

theorem free_phase_pi : freeMatrix Real.pi = -(1 : Operator) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [freeMatrix, su2Matrix, phase]

theorem free_phase_zero : freeMatrix 0 = (1 : Operator) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [freeMatrix, su2Matrix, phase]

theorem phase_pi_negates_outgoing_state (speed : Real) (nonzero : speed ≠ 0) :
    outgoingState speed (Real.pi * speed) = -outgoingState speed 0 := by
  have phaseCancellation : Real.pi * speed / speed = Real.pi :=
    mul_div_cancel_right₀ Real.pi nonzero
  unfold outgoingState molecularOperator pulseFreePulseMatrix
  rw [phaseCancellation, zero_div, free_phase_pi, free_phase_zero]
  simp [Matrix.neg_mulVec]

def equalTrialProbability (first second : StateVector) : Real :=
  (transitionProbability first + transitionProbability second) / 2

def meanAmplitude (first second : StateVector) : StateVector :=
  fun index => (first index + second index) / 2

theorem independent_trial_average_is_not_amplitude_average :
    NormalizedAt (outgoingState 1 0) ∧ NormalizedAt (outgoingState 1 Real.pi) ∧
      equalTrialProbability (outgoingState 1 0) (outgoingState 1 Real.pi) = 1 ∧
      transitionProbability (meanAmplitude (outgoingState 1 0) (outgoingState 1 Real.pi)) = 0 ∧
      normSquared (meanAmplitude (outgoingState 1 0) (outgoingState 1 Real.pi)) = 0 := by
  have opposite : outgoingState 1 Real.pi = -outgoingState 1 0 := by
    simpa using phase_pi_negates_outgoing_state 1 (by norm_num)
  have meanZero : meanAmplitude (outgoingState 1 0) (outgoingState 1 Real.pi) = 0 := by
    ext index
    simp [meanAmplitude, opposite]
  refine ⟨molecule_is_normalized _ _, molecule_is_normalized _ _, ?_, ?_, ?_⟩
  · change (moleculeProbability 1 0 + moleculeProbability 1 Real.pi) / 2 = 1
    norm_num [molecule_probability_formula]
  · rw [meanZero]
    norm_num [transitionProbability]
  · rw [meanZero]
    norm_num [normSquared]

def beamWeight (speed : Real) : Real :=
  2 * speed ^ 3 * Real.exp (-(speed ^ 2))

abbrev positiveSpeedMeasure : Measure Real := volume.restrict (Ioi 0)

def beamProbability (phaseScale : Real) : Real :=
  ∫ speed, beamWeight speed * moleculeProbability speed phaseScale ∂positiveSpeedMeasure

theorem positive_beam_weight (speed : Real) (positive : 0 < speed) : 0 < beamWeight speed := by
  unfold beamWeight
  positivity

theorem beam_weight_integrable : Integrable beamWeight positiveSpeedMeasure := by
  have gaussian := integrableOn_rpow_mul_exp_neg_rpow
    (p := (2 : Real)) (s := (3 : Real)) (by norm_num) (by norm_num)
  change Integrable (fun speed : Real => 2 * speed ^ 3 * Real.exp (-(speed ^ 2)))
    (volume.restrict (Ioi 0))
  simpa [Real.rpow_natCast, mul_assoc] using gaussian.const_mul 2

theorem beam_weight_normalized : (∫ speed, beamWeight speed ∂positiveSpeedMeasure) = 1 := by
  have gaussian := integral_rpow_mul_exp_neg_rpow
    (p := (2 : Real)) (q := (3 : Real)) (by norm_num) (by norm_num)
  have value : (∫ speed in Ioi (0 : Real), speed ^ 3 * Real.exp (-(speed ^ 2))) = 1 / 2 := by
    norm_num [Real.rpow_natCast] at gaussian
    exact gaussian
  simp only [beamWeight, mul_assoc, integral_const_mul, value]
  norm_num

theorem weighted_response_integrable (phaseScale : Real) :
    Integrable (fun speed => beamWeight speed * moleculeProbability speed phaseScale)
      positiveSpeedMeasure := by
  have measurable : Measurable (fun speed => beamWeight speed * moleculeProbability speed phaseScale) := by
    simp_rw [molecule_probability_formula]
    unfold beamWeight
    fun_prop
  apply beam_weight_integrable.mono' measurable.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with speed positive
  have bounds := molecule_probability_is_admissible speed phaseScale
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (positive_beam_weight speed positive),
    abs_of_nonneg bounds.1]
  exact mul_le_of_le_one_right (le_of_lt (positive_beam_weight speed positive)) bounds.2

theorem beam_probability_is_admissible (phaseScale : Real) :
    0 ≤ beamProbability phaseScale ∧ beamProbability phaseScale ≤ 1 := by
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with speed positive
    exact mul_nonneg (le_of_lt (positive_beam_weight speed positive))
      (molecule_probability_is_admissible speed phaseScale).1
  · rw [← beam_weight_normalized]
    apply integral_mono_ae (weighted_response_integrable phaseScale) beam_weight_integrable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with speed positive
    exact mul_le_of_le_one_right (le_of_lt (positive_beam_weight speed positive))
      (molecule_probability_is_admissible speed phaseScale).2

theorem above_selected_speed_has_partial_transition (speed : Real) (faster : 1 < speed) :
    0 < moleculeProbability speed 0 ∧ moleculeProbability speed 0 < 1 := by
  have positive : 0 < speed := lt_trans (by norm_num) faster
  have anglePositive : 0 < Real.pi / 2 / speed := div_pos Real.pi_div_two_pos positive
  have angleUpper : Real.pi / 2 / speed < Real.pi / 2 := by
    apply (div_lt_iff₀ positive).2
    nlinarith [Real.pi_pos]
  have sinePositive := Real.sin_pos_of_pos_of_lt_pi anglePositive
    (lt_trans angleUpper (by linarith [Real.pi_pos]))
  have cosinePositive := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], angleUpper⟩
  simp only [molecule_probability_formula, zero_div, Real.cos_zero, one_pow, mul_one]
  exact ⟨sq_pos_of_pos sinePositive, by
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 2 / speed), sq_pos_of_pos cosinePositive]⟩

theorem positive_speed_interval_has_positive_measure :
    0 < positiveSpeedMeasure (Ioo (2 : Real) 3) := by
  rw [Measure.restrict_apply measurableSet_Ioo]
  have subset : Ioo (2 : Real) 3 ⊆ Ioi 0 :=
    fun _ member => lt_trans (by norm_num : (0 : Real) < 2) member.1
  rw [inter_eq_left.mpr subset]
  norm_num

/-- Exact resonance removes free-region phase mismatch, not speed dependence
of the pulse area. No numerical quadrature is needed for the strict bound. -/
theorem resonant_beam_has_incomplete_inversion :
    0 < beamProbability 0 ∧ beamProbability 0 < 1 := by
  let response : Real -> Real := fun speed => beamWeight speed * moleculeProbability speed 0
  let deficit : Real -> Real := fun speed => beamWeight speed * (1 - moleculeProbability speed 0)
  have responseNonnegative : 0 ≤ᵐ[positiveSpeedMeasure] response := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with speed positive
    exact mul_nonneg (le_of_lt (positive_beam_weight speed positive))
      (molecule_probability_is_admissible speed 0).1
  have deficitNonnegative : 0 ≤ᵐ[positiveSpeedMeasure] deficit := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with speed positive
    exact mul_nonneg (le_of_lt (positive_beam_weight speed positive))
      (sub_nonneg.mpr (molecule_probability_is_admissible speed 0).2)
  have deficitIntegrable : Integrable deficit positiveSpeedMeasure := by
    simpa only [deficit, mul_sub, mul_one] using
      beam_weight_integrable.sub (weighted_response_integrable 0)
  have responseSupport : Ioo (2 : Real) 3 ⊆ Function.support response := by
    intro speed member
    have faster : 1 < speed := by linarith [member.1]
    exact ne_of_gt (mul_pos (positive_beam_weight speed (by linarith))
      (above_selected_speed_has_partial_transition speed faster).1)
  have deficitSupport : Ioo (2 : Real) 3 ⊆ Function.support deficit := by
    intro speed member
    have faster : 1 < speed := by linarith [member.1]
    exact ne_of_gt (mul_pos (positive_beam_weight speed (by linarith))
      (sub_pos.mpr (above_selected_speed_has_partial_transition speed faster).2))
  have positiveResponse : 0 < ∫ speed, response speed ∂positiveSpeedMeasure :=
    (integral_pos_iff_support_of_nonneg_ae responseNonnegative (weighted_response_integrable 0)).2
      (lt_of_lt_of_le positive_speed_interval_has_positive_measure (measure_mono responseSupport))
  have positiveDeficit : 0 < ∫ speed, deficit speed ∂positiveSpeedMeasure :=
    (integral_pos_iff_support_of_nonneg_ae deficitNonnegative deficitIntegrable).2
      (lt_of_lt_of_le positive_speed_interval_has_positive_measure (measure_mono deficitSupport))
  have deficitValue : (∫ speed, deficit speed ∂positiveSpeedMeasure) = 1 - beamProbability 0 := by
    simp only [deficit, mul_sub, mul_one, integral_sub beam_weight_integrable
      (weighted_response_integrable 0), beam_weight_normalized, beamProbability]
  exact ⟨positiveResponse, by rw [deficitValue] at positiveDeficit; linarith⟩

theorem coherent_molecules_do_not_imply_complete_beam_inversion :
    (∀ speed : Real, 0 < speed -> NormalizedAt (outgoingState speed 0)) ∧
      moleculeProbability 1 0 = 1 ∧ 0 < beamProbability 0 ∧ beamProbability 0 < 1 :=
  ⟨fun speed _ => molecule_is_normalized speed 0, selected_speed_inverts,
    resonant_beam_has_incomplete_inversion⟩

/-!
Independent use of the Bohm/DGZ transport logic for a translating trap, not
an additional claim about Ramsey's apparatus. With hbar = mass = 1, the
potential is (x - 3t)^2/32 and the Gaussian position variance is 2. The same
wave supplies the actual Schrodinger derivatives and the guidance velocity.
-/
namespace GuidedTrapTransport

open PhysicsLogic.Framework.GuidedDensityTransport ProbabilityTheory

def amplitude (time position : Real) : Real :=
  Real.sqrt ((Real.sqrt (4 * Real.pi))⁻¹) * Real.exp (-(position - 3 * time) ^ 2 / 8)

def phase (time position : Real) : Real := 3 * position - 37 * time / 8

def phaseFactor (time position : Real) : Complex := Complex.exp (Complex.I * (phase time position : Complex))

def wave (time position : Real) : Complex := (amplitude time position : Complex) * phaseFactor time position

theorem the_trap_amplitude_is_positive (time position : Real) : 0 < amplitude time position := by
  unfold amplitude
  positivity

theorem the_actual_trap_born_density_is_gaussian (time position : Real) :
    Complex.normSq (wave time position) = gaussianPDFReal (3 * time) 2 position := by
  have unit : Complex.normSq (phaseFactor time position) = 1 := by
    simp [phaseFactor, Complex.normSq_eq_norm_sq, Complex.norm_exp]
  have density : amplitude time position ^ 2 = gaussianPDFReal (3 * time) 2 position := by
    rw [amplitude, mul_pow, Real.sq_sqrt (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have scale : 2 * Real.pi * (2 : Real) = 4 * Real.pi := by ring
    simp only [gaussianPDFReal_def, NNReal.coe_ofNat]
    rw [scale]
    norm_num only
    congr 1
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [wave, Complex.normSq_mul, unit, mul_one]
  simpa [Complex.normSq_apply, pow_two] using density

theorem the_actual_trap_wave_is_square_integrable (time : Real) : MemLp (wave time) 2 volume := by
  have measurable : AEStronglyMeasurable (wave time) volume := by
    unfold wave phaseFactor phase amplitude
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm measurable).mpr
  have norms : (fun position => ‖wave time position‖ ^ 2) = gaussianPDFReal (3 * time) 2 := by
    funext position
    rw [← Complex.normSq_eq_norm_sq, the_actual_trap_born_density_is_gaussian]
  rw [norms]
  exact integrable_gaussianPDFReal _ _

theorem the_actual_trap_born_measure_is_gaussian (time : Real) :
    bornMeasure volume (wave time) = gaussianReal (3 * time) 2 := by
  rw [gaussianReal_of_var_ne_zero _ (by norm_num)]
  unfold bornMeasure
  congr 1
  funext position
  rw [the_actual_trap_born_density_is_gaussian]
  rfl

theorem the_trap_amplitude_has_its_spatial_derivative (time position : Real) :
    HasDerivAt (amplitude time) (-(position - 3 * time) / 4 * amplitude time position) position := by
  have exponent := (((hasDerivAt_id position).sub_const (3 * time)).pow 2).neg.div_const 8
  convert exponent.exp.const_mul (Real.sqrt ((Real.sqrt (4 * Real.pi))⁻¹)) using 1
  simp [amplitude]
  ring

theorem the_trap_amplitude_has_its_time_derivative (time position : Real) :
    HasDerivAt (fun later => amplitude later position)
      (3 * (position - 3 * time) / 4 * amplitude time position) time := by
  have exponent := ((((hasDerivAt_id time).const_mul 3).const_sub position).pow 2).neg.div_const 8
  convert exponent.exp.const_mul (Real.sqrt ((Real.sqrt (4 * Real.pi))⁻¹)) using 1
  simp [amplitude]
  ring

def spaceLogDerivative (time position : Real) : Complex :=
  ((-(position - 3 * time) / 4 : Real) : Complex) + Complex.I * 3

def timeLogDerivative (time position : Real) : Complex :=
  ((3 * (position - 3 * time) / 4 : Real) : Complex) - Complex.I * (37 / 8)

theorem the_trap_wave_has_its_spatial_derivative (time position : Real) :
    HasDerivAt (wave time) (spaceLogDerivative time position * wave time position) position := by
  have phaseDerivative : HasDerivAt (phase time) 3 position := by
    simpa only [mul_one] using ((hasDerivAt_id position).const_mul 3).sub_const (37 * time / 8)
  have result := (the_trap_amplitude_has_its_spatial_derivative time position).ofReal_comp.mul
    (phaseDerivative.ofReal_comp.const_mul Complex.I).cexp
  convert result using 1
  simp [wave, phaseFactor, spaceLogDerivative, Complex.ofReal_mul]
  ring

theorem the_trap_wave_has_its_time_derivative (time position : Real) :
    HasDerivAt (fun later => wave later position)
      (timeLogDerivative time position * wave time position) time := by
  have phaseDerivative : HasDerivAt (fun later => phase later position) (-37 / 8) time := by
    convert (((hasDerivAt_id time).const_mul 37).div_const 8).const_sub (3 * position) using 1
    ring
  have result := (the_trap_amplitude_has_its_time_derivative time position).ofReal_comp.mul
    (phaseDerivative.ofReal_comp.const_mul Complex.I).cexp
  convert result using 1
  simp [wave, phaseFactor, timeLogDerivative, Complex.ofReal_mul]
  ring

theorem the_trap_wave_has_its_second_spatial_derivative (time position : Real) :
    HasDerivAt (deriv (wave time))
      ((-(1 : Complex) / 4 + spaceLogDerivative time position ^ 2) * wave time position) position := by
  have logarithmDerivative : HasDerivAt (spaceLogDerivative time) (-(1 : Complex) / 4) position := by
    convert ((((hasDerivAt_id position).sub_const (3 * time)).neg.div_const 4).ofReal_comp.add_const
      (Complex.I * 3)) using 1
    norm_num
  have actual : deriv (wave time) = fun point => spaceLogDerivative time point * wave time point :=
    funext (fun point => (the_trap_wave_has_its_spatial_derivative time point).deriv)
  rw [actual]
  convert logarithmDerivative.mul (the_trap_wave_has_its_spatial_derivative time position) using 1
  ring

theorem the_actual_wave_solves_the_translating_trap_schrodinger_equation (time position : Real) :
    Complex.I * deriv (fun later => wave later position) time =
      -(1 / 2 : Complex) * deriv (deriv (wave time)) position +
        (((position - 3 * time) ^ 2 / 32 : Real) : Complex) * wave time position := by
  rw [(the_trap_wave_has_its_time_derivative time position).deriv,
    (the_trap_wave_has_its_second_spatial_derivative time position).deriv]
  simp only [spaceLogDerivative, timeLogDerivative, Complex.ofReal_sub,
    Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring

theorem the_actual_trap_wave_has_no_nodes (time position : Real) : wave time position ≠ 0 := by
  intro zero
  have positive := gaussianPDFReal_pos (3 * time) 2 position (by norm_num)
  rw [← the_actual_trap_born_density_is_gaussian, zero] at positive
  norm_num at positive

def guidanceVelocity (time position : Real) : Real := (deriv (wave time) position / wave time position).im

theorem the_actual_guidance_velocity_is_three (time position : Real) : guidanceVelocity time position = 3 := by
  rw [guidanceVelocity, (the_trap_wave_has_its_spatial_derivative time position).deriv,
    mul_div_cancel_right₀ _ (the_actual_trap_wave_has_no_nodes time position)]
  simp [spaceLogDerivative]

def evolve (initial later position : Real) : Real := position + 3 * (later - initial)

theorem the_actual_trap_trajectories_follow_the_same_wave_guidance (initial later position : Real) :
    HasDerivAt (fun time => evolve initial time position)
      (guidanceVelocity later (evolve initial later position)) later := by
  rw [the_actual_guidance_velocity_is_three]
  simpa only [mul_one] using
    (((hasDerivAt_id later).sub_const initial).const_mul 3).const_add position

def model (offset : Real) : Model Real Real where
  coordinateMeasure := volume
  wave := wave
  ensemble := fun time => gaussianReal (3 * time + offset) 2
  evolve := evolve

theorem the_model_born_law_is_the_actual_trap_wave_law (offset time : Real) :
    (model offset).bornLaw time = gaussianReal (3 * time) 2 :=
  the_actual_trap_born_measure_is_gaussian time

theorem the_actual_trap_wave_is_normalized (offset time : Real) :
    (model offset).NormalizedBornStateAt time := by
  refine ⟨the_actual_trap_wave_is_square_integrable time, ?_⟩
  rw [the_model_born_law_is_the_actual_trap_wave_law]
  infer_instance

theorem the_actual_trap_maps_are_measurable_embeddings (initial later : Real) :
    MeasurableEmbedding (evolve initial later) :=
  (Homeomorph.addRight (3 * (later - initial))).toMeasurableEquiv.measurableEmbedding

theorem the_trap_ensemble_and_born_law_have_common_transport (offset initial later : Real) :
    (model offset).CommonTransportAt initial later := by
  refine ⟨(the_actual_trap_maps_are_measurable_embeddings initial later).measurable.aemeasurable,
    (the_actual_trap_maps_are_measurable_embeddings initial later).measurable.aemeasurable, ?_, ?_⟩
  · rw [the_model_born_law_is_the_actual_trap_wave_law, the_model_born_law_is_the_actual_trap_wave_law]
    change gaussianReal (3 * later) 2 =
      (gaussianReal (3 * initial) 2).map (fun position => position + 3 * (later - initial))
    rw [gaussianReal_map_add_const]
    congr 1
    ring
  · change gaussianReal (3 * later + offset) 2 =
      (gaussianReal (3 * initial + offset) 2).map (fun position => position + 3 * (later - initial))
    rw [gaussianReal_map_add_const]
    congr 1
    ring

theorem actual_trap_equilibrium_requires_zero_offset (offset time : Real) :
    (model offset).QuantumEquilibriumAt time ↔ offset = 0 := by
  change gaussianReal (3 * time + offset) 2 = (model offset).bornLaw time ↔ offset = 0
  rw [the_model_born_law_is_the_actual_trap_wave_law]
  constructor
  · intro same
    have means := congrArg (fun law : Measure Real => ∫ position, position ∂law) same
    simp only [integral_id_gaussianReal] at means
    linarith
  · intro zero
    simp [zero]

theorem the_actual_trap_wave_has_a_nontrivial_initial_event :
    (model 0).NontrivialBornEventAt 0 := by
  have positive (lower : Real) : 0 < gaussianReal 0 2 (Icc lower (lower + 1)) := by
    apply bot_lt_iff_ne_bot.mpr
    intro zero
    have volumeZero := gaussianReal_absolutelyContinuous' 0 (v := 2) (by norm_num) zero
    norm_num [Real.volume_Icc] at volumeZero
  refine ⟨Icc 0 1, measurableSet_Icc, ?_, ?_⟩ <;>
    rw [the_model_born_law_is_the_actual_trap_wave_law, mul_zero]
  · simpa using positive 0
  · by_contra notSmall
    have full : gaussianReal 0 2 (Icc (0 : Real) 1) = 1 :=
      le_antisymm prob_le_one (le_of_not_gt notSmall)
    have complementZero : gaussianReal 0 2 (Icc (0 : Real) 1)ᶜ = 0 := by
      rw [measure_compl measurableSet_Icc (measure_ne_top _ _), measure_univ, full, tsub_self]
    have outside : Icc (2 : Real) 3 ⊆ (Icc (0 : Real) 1)ᶜ := by
      intro position interval inside
      linarith [interval.1, inside.2]
    have nonzero := positive 2
    norm_num at nonzero
    exact (ne_of_gt nonzero) (measure_mono_null outside complementZero)

theorem the_public_api_propagates_the_actual_normalized_trap_ensemble :
    (model 0).NonvacuousBornEquivarianceAt 0 2 :=
  (model 0).an_initially_normalized_nontrivial_born_law_has_nonvacuous_equivariance
    0 2 (by norm_num) (the_actual_trap_wave_is_normalized 0 0)
    the_actual_trap_wave_has_a_nontrivial_initial_event
    (the_actual_trap_wave_is_square_integrable 2).aestronglyMeasurable
    (the_trap_ensemble_and_born_law_have_common_transport 0 0 2)
    ((actual_trap_equilibrium_requires_zero_offset 0 0).mpr rfl)

theorem the_public_api_transports_actual_configuration_events
    (event : Set Real) (measurable : MeasurableSet event) :
    (model 0).bornLaw 2 event = (model 0).bornLaw 0 (evolve 0 2 ⁻¹' event) :=
  (model 0).transported_born_events_use_the_actual_configuration_preimage 0 2
    (the_trap_ensemble_and_born_law_have_common_transport 0 0 2) event measurable

def positionRecord (position : Real) : Real := 2 * position - 1

theorem the_public_api_gives_normalized_detector_statistics :
    ((model 0).ensemble 2).map positionRecord = ((model 0).bornLaw 2).map positionRecord ∧
      IsProbabilityMeasure (((model 0).ensemble 2).map positionRecord) :=
  (model 0).a_measurable_record_of_an_equivariant_ensemble_has_normalized_born_statistics 0 2
    the_public_api_propagates_the_actual_normalized_trap_ensemble positionRecord (by
      apply Measurable.aemeasurable
      unfold positionRecord
      fun_prop)

theorem the_public_api_excludes_exact_equilibration_of_the_displaced_ensemble (time : Real) :
    ¬(model 2).QuantumEquilibriumAt time := by
  apply (model 2).injective_transport_cannot_create_exact_equilibrium_from_nonequilibrium 0 time
    (the_trap_ensemble_and_born_law_have_common_transport 2 0 time)
    (the_actual_trap_maps_are_measurable_embeddings 0 time)
  rw [actual_trap_equilibrium_requires_zero_offset]
  norm_num

theorem the_independent_trap_retains_actual_dynamics_and_born_statistics :
    (∀ time position, Complex.I * deriv (fun later => wave later position) time =
      -(1 / 2 : Complex) * deriv (deriv (wave time)) position +
        (((position - 3 * time) ^ 2 / 32 : Real) : Complex) * wave time position) ∧
    (∀ initial later position, HasDerivAt (fun time => evolve initial time position)
      (guidanceVelocity later (evolve initial later position)) later) ∧
    (model 0).NonvacuousBornEquivarianceAt 0 2 ∧
    ((model 0).ensemble 2).map positionRecord = ((model 0).bornLaw 2).map positionRecord ∧
      IsProbabilityMeasure (((model 0).ensemble 2).map positionRecord) :=
  ⟨the_actual_wave_solves_the_translating_trap_schrodinger_equation,
    the_actual_trap_trajectories_follow_the_same_wave_guidance,
    the_public_api_propagates_the_actual_normalized_trap_ensemble,
    the_public_api_gives_normalized_detector_statistics⟩

end GuidedTrapTransport

namespace CentralFieldSpectroscopy

open PhysicsLogic.Framework.SpinHalfCentralField

/-- A constructed positive-coupling p doublet, in dimensionless energy
units. These are not fitted constants for an empirical atom. -/
def atomicP : Doublet := ⟨1, 0, 2⟩

def oppositeCouplingP : Doublet := ⟨1, 0, -2⟩

def unpairedS : Doublet := ⟨0, 0, 2⟩

theorem an_s_orbital_has_two_states_and_no_fictitious_lower_partner :
    unpairedS.occupiedStateCount 1 = 2 ∧ ¬unpairedS.PhysicalPartners := by
  constructor
  · simpa [unpairedS] using
      unpairedS.s_orbital_occupation_counts_only_the_physical_two_states rfl 1
  · exact (unpairedS.s_orbital_has_no_spin_orbit_shift rfl).2

theorem the_atomic_p_doublet_has_a_nonzero_physical_spectrum :
    atomicP.NonvacuousSpinOrbitDoublet :=
  atomicP.nonzero_coupling_realizes_nonvacuous_doublet (by decide) (by norm_num [atomicP])

theorem the_opposite_coupling_has_a_nonzero_physical_spectrum :
    oppositeCouplingP.NonvacuousSpinOrbitDoublet :=
  oppositeCouplingP.nonzero_coupling_realizes_nonvacuous_doublet
    (by decide) (by norm_num [oppositeCouplingP])

theorem the_same_interaction_formula_gives_opposite_level_orders :
    atomicP.higherEnergy = 1 ∧ atomicP.lowerEnergy = -2 ∧
      oppositeCouplingP.higherEnergy = -1 ∧ oppositeCouplingP.lowerEnergy = 2 := by
  rw [atomicP.higher_energy_formula, atomicP.lower_energy_formula (by decide),
    oppositeCouplingP.higher_energy_formula, oppositeCouplingP.lower_energy_formula (by decide)]
  norm_num [atomicP, oppositeCouplingP]

theorem a_nonzero_spin_orbit_splitting_does_not_select_nuclear_ordering :
    atomicP.NonvacuousSpinOrbitDoublet ∧ ¬atomicP.higherEnergy < atomicP.lowerEnergy := by
  refine ⟨the_atomic_p_doublet_has_a_nonzero_physical_spectrum, ?_⟩
  rw [atomicP.higher_j_is_lower_iff_negative_coupling (by decide)]
  norm_num [atomicP]

theorem the_degeneracies_are_four_and_two_in_both_orders :
    atomicP.higherCapacity = 4 ∧ atomicP.lowerCapacity = 2 ∧
      oppositeCouplingP.higherCapacity = 4 ∧ oppositeCouplingP.lowerCapacity = 2 := by
  decide

theorem chemical_potential_zero_selects_different_subshell_counts :
    atomicP.occupiedStateCount 0 = 2 ∧ oppositeCouplingP.occupiedStateCount 0 = 4 := by
  obtain ⟨atomicHigher, atomicLower, oppositeHigher, oppositeLower⟩ :=
    the_same_interaction_formula_gives_opposite_level_orders
  have atomicCount := atomicP.chemical_potential_in_reversed_gap_fills_only_lower_j 0
    (by rw [atomicLower]; norm_num) (by rw [atomicHigher]; norm_num)
  have oppositeCount := oppositeCouplingP.chemical_potential_in_nuclear_gap_fills_only_higher_j 0
    (by rw [oppositeHigher]; norm_num) (by rw [oppositeLower]; norm_num)
  exact ⟨atomicCount, oppositeCount⟩

theorem the_weighted_centroid_is_not_the_unweighted_level_midpoint :
    (atomicP.higherCapacity : Real) * atomicP.higherEnergy +
        (atomicP.lowerCapacity : Real) * atomicP.lowerEnergy = 0 ∧
      (atomicP.higherEnergy + atomicP.lowerEnergy) / 2 = -(1 / 2 : Real) := by
  constructor
  · simpa [atomicP] using
      atomicP.degeneracy_weighted_energy_has_unchanged_centroid (by decide)
  · rw [the_same_interaction_formula_gives_opposite_level_orders.1,
      the_same_interaction_formula_gives_opposite_level_orders.2.1]
    norm_num

theorem a_common_energy_reference_shift_preserves_the_filled_subshell :
    (atomicP.shiftEnergyOrigin 7).occupiedStateCount 7 = 2 := by
  have shift := atomicP.shifting_energy_and_chemical_potential_preserves_occupation 7 0
  simpa using shift.trans chemical_potential_zero_selects_different_subshell_counts.1

theorem shifting_levels_without_the_chemical_potential_changes_occupation :
    (atomicP.shiftEnergyOrigin 7).occupiedStateCount 0 = 0 := by
  obtain ⟨higher, lower⟩ := atomicP.energy_origin_shift_translates_both_levels 7
  rw [the_same_interaction_formula_gives_opposite_level_orders.1] at higher
  rw [the_same_interaction_formula_gives_opposite_level_orders.2.1] at lower
  norm_num [Doublet.occupiedStateCount, higher, lower]

end CentralFieldSpectroscopy

namespace FrameTransport

/-- Independent angular-energy data: detuning 8, coupling 3, drive 3,
and laboratory levels -2 and 9. This is a constant-drive segment. -/
def frame : LinearPhaseFrame where
  angularRate := ![2, 5]

def effectiveGenerator : Operator := rotatingGenerator (3 / 5) (4 / 5) 10

def laboratoryGenerator (time : Real) : Operator :=
  !![-2, 3 * phase (3 * time); 3 * phase (-3 * time), 9]

def rotatingHistory (start : Real) : Real -> StateVector :=
  frame.rotatingPulseHistoryFrom (3 / 5) (4 / 5) 10 start lowerState

def laboratoryHistory (start : Real) : Real -> StateVector :=
  frame.pulseHistoryFrom (3 / 5) (4 / 5) 10 start lowerState

theorem the_library_reconstructs_the_actual_laboratory_generator (time : Real) :
    frame.generatorAt (fun _ => effectiveGenerator) time = laboratoryGenerator time := by
  ext i j
  rw [LinearPhaseFrame.transformed_generator_entry]
  fin_cases i <;> fin_cases j <;>
    norm_num [frame, effectiveGenerator, laboratoryGenerator, rotatingGenerator, phase]

theorem the_library_supplies_nonvacuous_frame_dynamics (start : Real) :
    frame.NonvacuousFrameDynamicsAt (fun _ => effectiveGenerator) (rotatingHistory start) :=
  frame.physical_pulse_from_entrance_has_nonvacuous_frame_dynamics
    (3 / 5) (4 / 5) 10 start (by norm_num) lowerState lower_state_is_normalized

theorem the_library_solves_the_actual_laboratory_equation (start : Real) :
    SolvesTimeDependentSchrodingerAt laboratoryGenerator (laboratoryHistory start) := by
  have dynamics : SolvesTimeDependentSchrodingerAt
      (frame.generatorAt (fun _ => effectiveGenerator)) (laboratoryHistory start) :=
    (the_library_supplies_nonvacuous_frame_dynamics start).2.2.1
  intro time index
  simpa only [the_library_reconstructs_the_actual_laboratory_generator] using dynamics time index

theorem the_library_retains_the_specified_entrance_state (start : Real) :
    laboratoryHistory start start = lowerState :=
  frame.physical_pulse_attains_the_actual_entrance_state (3 / 5) (4 / 5) 10 start lowerState

theorem the_library_preserves_the_energy_basis_probabilities (start time : Real) (index : Fin 2) :
    Complex.normSq (laboratoryHistory start time index) = Complex.normSq (rotatingHistory start time index) :=
  frame.phase_transformation_preserves_each_energy_basis_probability time (rotatingHistory start time) index

theorem the_laboratory_pulse_is_normalized (start time : Real) :
    NormalizedAt (laboratoryHistory start time) :=
  (the_library_supplies_nonvacuous_frame_dynamics start).2.2.2.1 time

theorem the_detuned_laboratory_probability_keeps_the_actual_coupling (start time : Real) :
    transitionProbability (laboratoryHistory start time) =
      (9 / 25) * Real.sin (5 * (time - start)) ^ 2 := by
  rw [transitionProbability, the_library_preserves_the_energy_basis_probabilities]
  have angle : (10 : Real) * (time - start) / 2 = 5 * (time - start) := by ring
  simp [rotatingHistory, LinearPhaseFrame.rotatingPulseHistoryFrom, angle,
    LinearPhaseFrame.transformState, lowerState, pulseMatrix, su2Matrix,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.normSq_mul,
    LinearPhaseFrame.component_phase_has_unit_norm, Complex.normSq_ofReal,
    -Complex.ofReal_sin, -Complex.ofReal_cos]
  ring

theorem omitting_the_frame_term_loses_the_actual_laboratory_solution :
    SolvesTimeDependentSchrodingerAt laboratoryGenerator (laboratoryHistory 0) ∧
      ¬SolvesTimeDependentSchrodingerAt
        (frame.conjugatedGeneratorAt (fun _ => effectiveGenerator)) (laboratoryHistory 0) := by
  refine ⟨the_library_solves_the_actual_laboratory_equation 0, ?_⟩
  intro alleged
  have incompatible := ((the_library_solves_the_actual_laboratory_equation 0) 0 0).unique (alleged 0 0)
  rw [the_library_retains_the_specified_entrance_state] at incompatible
  have imaginary := congrArg Complex.im incompatible
  norm_num [laboratoryGenerator, effectiveGenerator, frame, rotatingGenerator, phase, lowerState,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, LinearPhaseFrame.conjugated_generator_entry] at imaginary

end FrameTransport

namespace PhysicalPulseScale

structure Setup where
  coupling : Real
  pulseLength : Real
  freeLength : Real
  speedScale : Real

def Setup.PhysicalAt (setup : Setup) : Prop :=
  0 < setup.coupling ∧ 0 < setup.pulseLength ∧
    0 < setup.freeLength ∧ 0 < setup.speedScale

def Setup.area (setup : Setup) : Real :=
  2 * setup.coupling * setup.pulseLength / setup.speedScale

def Setup.operatorAt (setup : Setup) (detuning speed : Real) : Operator :=
  pulseFreePulseMatrix 1 0 (setup.coupling * setup.pulseLength / (setup.speedScale * speed))
    (detuning * setup.freeLength / (2 * setup.speedScale * speed))

def Setup.probabilityAt (setup : Setup) (detuning speed : Real) : Real :=
  transitionProbability ((setup.operatorAt detuning speed).mulVec lowerState)

theorem the_library_evolves_the_calibrated_pulse (setup : Setup) (initial : StateVector) :
    SolvesSchrodingerAt (rotatingGenerator 1 0 (2 * setup.coupling))
      (fun time => (pulseMatrix 1 0 ((2 * setup.coupling) * time / 2)).mulVec initial) :=
  pulse_solves_schrodinger 1 0 (2 * setup.coupling) (by norm_num) initial

theorem the_library_gives_a_coherent_physical_beam (setup : Setup)
    (physical : setup.PhysicalAt) (detuning speed : Real) (positive : 0 < speed) :
    0 < setup.pulseLength / (setup.speedScale * speed) ∧
      NonvacuousCoherentTransitionAt (setup.operatorAt detuning speed) lowerState
        ((setup.operatorAt detuning speed).mulVec lowerState) (setup.probabilityAt detuning speed) := by
  have evolution := pulse_free_pulse_realizes_coherent_transition 1 0
    (setup.coupling * setup.pulseLength / (setup.speedScale * speed))
    (detuning * setup.freeLength / (2 * setup.speedScale * speed)) (by norm_num)
  exact ⟨div_pos physical.2.1 (mul_pos physical.2.2.2 positive),
    evolution.1, evolution.2.1, rfl, rfl⟩

theorem the_probability_keeps_both_pulse_and_free_time (setup : Setup) (detuning speed : Real) :
    setup.probabilityAt detuning speed =
      Real.sin (setup.area / speed) ^ 2 *
        Real.cos (detuning * setup.freeLength / (2 * setup.speedScale * speed)) ^ 2 := by
  unfold Setup.probabilityAt Setup.operatorAt
  rw [pulse_free_pulse_transition_probability]
  have doubled : setup.area / speed =
      2 * (setup.coupling * setup.pulseLength / (setup.speedScale * speed)) := by
    dsimp [Setup.area]
    field_simp
  rw [doubled, Real.sin_two_mul]
  ring

def slower : Setup := ⟨Real.pi / 4, 1, 1, 1⟩
def faster : Setup := ⟨Real.pi / 2, 1, 1, 2⟩

theorem equal_physical_areas_and_resonant_peaks_do_not_fix_the_frequency_response :
    slower.PhysicalAt ∧ faster.PhysicalAt ∧ slower.area = faster.area ∧
      slower.probabilityAt 0 1 = 1 ∧ faster.probabilityAt 0 1 = 1 ∧
      slower.probabilityAt Real.pi 1 = 0 ∧ faster.probabilityAt Real.pi 1 = 1 / 2 ∧
      ¬slower.probabilityAt Real.pi 1 = faster.probabilityAt Real.pi 1 := by
  have slowPhysical : slower.PhysicalAt := by
    exact ⟨by dsimp [slower]; positivity, by norm_num [slower],
      by norm_num [slower], by norm_num [slower]⟩
  have fastPhysical : faster.PhysicalAt := by
    exact ⟨by dsimp [faster]; positivity, by norm_num [faster],
      by norm_num [faster], by norm_num [faster]⟩
  have slowArea : slower.area = Real.pi / 2 := by dsimp [Setup.area, slower]; ring
  have fastArea : faster.area = Real.pi / 2 := by dsimp [Setup.area, faster]; ring
  have slowResonant : slower.probabilityAt 0 1 = 1 := by
    rw [the_probability_keeps_both_pulse_and_free_time, slowArea]
    norm_num [slower]
  have fastResonant : faster.probabilityAt 0 1 = 1 := by
    rw [the_probability_keeps_both_pulse_and_free_time, fastArea]
    norm_num [faster]
  have slowDetuned : slower.probabilityAt Real.pi 1 = 0 := by
    rw [the_probability_keeps_both_pulse_and_free_time, slowArea]
    norm_num [slower]
  have fastDetuned : faster.probabilityAt Real.pi 1 = 1 / 2 := by
    rw [the_probability_keeps_both_pulse_and_free_time, fastArea]
    norm_num [faster, div_pow, Real.sq_sqrt]
  refine ⟨slowPhysical, fastPhysical, slowArea.trans fastArea.symm, slowResonant,
    fastResonant, slowDetuned, fastDetuned, ?_⟩
  rw [slowDetuned, fastDetuned]
  norm_num

end PhysicalPulseScale

namespace ConventionalSinglePulse

/-- Effective near-resonant two-level dynamics with cyclic coupling 3 and
cyclic detuning 4. The generalized angular frequency is 10 pi. -/
def evolution (duration : Real) : Operator :=
  pulseMatrix (3 / 5) (4 / 5) ((10 * Real.pi) * duration / 2)

theorem the_library_preserves_the_cyclic_to_angular_frequency_conversion :
    SolvesSchrodingerAt (rotatingGenerator (3 / 5) (4 / 5) (10 * Real.pi))
      (fun duration => (evolution duration).mulVec lowerState) :=
  pulse_solves_schrodinger _ _ _ (by norm_num) lowerState

theorem the_library_realizes_the_detuned_single_pulse :
    NonvacuousCoherentTransitionAt (evolution (1 / 10)) lowerState
      ((evolution (1 / 10)).mulVec lowerState) (9 / 25) := by
  have angle : (10 * Real.pi) * (1 / 10) / 2 = Real.pi / 2 := by ring
  have physical := single_pulse_realizes_coherent_transition (3 / 5) (4 / 5)
    ((10 * Real.pi) * (1 / 10) / 2) (by norm_num)
  rw [angle] at physical
  norm_num at physical
  simpa only [evolution, angle] using physical

theorem a_second_pulse_is_not_the_conventional_single_region_response :
    transitionProbability ((evolution (1 / 10)).mulVec lowerState) = 9 / 25 ∧
      transitionProbability
        ((pulseFreePulseMatrix (3 / 5) (4 / 5) (Real.pi / 2) 0).mulVec lowerState) = 0 := by
  constructor
  · exact the_library_realizes_the_detuned_single_pulse.2.2.2.symm
  · rw [pulse_free_pulse_transition_probability]
    norm_num

end ConventionalSinglePulse

end PhysicsLogicConsumer.AMOSpectroscopy
