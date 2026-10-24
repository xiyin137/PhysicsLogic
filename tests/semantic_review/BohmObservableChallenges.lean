import PhysicsLogic.Papers.Bohm1952

/-! A diagnostic of the interpretation of the momentum observable, motivated by
Bohm Part I pp. 172-173 and Part II pp. 183-184. We reuse the actual normalized
oscillator wave in units hbar = mass = frequency = 1. This is not the paper's
box-release experiment and does not derive a measurement interaction, a pointer
distribution, or empirical inequivalence with quantum mechanics. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace BohmObservableChallenges
open MeasureTheory ProbabilityTheory
open PhysicsLogic.Papers.Bohm1952.StationaryGaussianOscillator
open PhysicsLogic.Philosophy.MathematicsAndNature
open PhysicsLogic.Framework

noncomputable section

def momentumWave (time position : Real) : Complex :=
  -Complex.I * deriv (wave time) position

def operatorKineticExpectation (time : Real) : Real :=
  (1 / 2) * ∫ position, Complex.normSq (momentumWave time position)

def guidingKineticExpectation (time : Real) : Real :=
  ∫ position, guidanceVelocity time position ^ 2 / 2
    ∂GuidedDensityTransport.bornMeasure volume (wave time)

/-- The interpretation being tested identifies the operator quadratic form with
the ensemble mean of the particle's guiding kinetic energy. Both states select
the same time and the same normalized wave, and values are identified literally.
The three Unit domains select one system, one quantity and one regime. -/
def kineticInterpretation :
    QuantityRepresentationContext Unit Real Real Unit Unit Real Real Unit where
  physicallyHasValueAt := fun _ time _ value _ => value = guidingKineticExpectation time
  mathematicalStateAdmissibleAt := fun _ _ => True
  mathematicalQuantityAdmissibleAt := fun _ _ => True
  representsStateAt := fun mathematicalTime physicalTime _ _ => mathematicalTime = physicalTime
  representsQuantityAt := fun _ _ _ _ => True
  assignsValueAt := fun _ time value _ => value = operatorKineticExpectation time
  representsValueAt := fun mathematicalValue physicalValue _ _ _ => mathematicalValue = physicalValue

theorem the_momentum_operator_uses_the_actual_spatial_derivative (time position : Real) :
    momentumWave time position = Complex.I * (position : Complex) * wave time position := by
  rw [momentumWave, (the_wave_has_its_actual_spatial_derivative time position).deriv]
  ring

theorem the_momentum_norm_square_is_position_square_times_born_density
    (time position : Real) :
    Complex.normSq (momentumWave time position) =
      position ^ 2 * gaussianPDFReal 0 (1 / 2) position := by
  rw [the_momentum_operator_uses_the_actual_spatial_derivative,
    Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_I,
    one_mul, the_actual_wave_has_the_stationary_born_density]
  simp [Complex.normSq_apply, pow_two]

theorem the_born_position_second_moment_is_finite :
    Integrable (fun position : Real => position ^ 2) (gaussianReal 0 (1 / 2)) := by
  exact (memLp_id_gaussianReal (μ := 0) (v := 1 / 2) 2).integrable_sq

theorem the_born_position_second_moment_is_one_half :
    (∫ position : Real, position ^ 2 ∂gaussianReal 0 (1 / 2)) = 1 / 2 := by
  have variance := variance_fun_id_gaussianReal (μ := 0) (v := 1 / 2)
  rw [variance_eq_integral measurable_id'.aemeasurable] at variance
  simpa using variance

theorem the_momentum_wave_is_square_integrable (time : Real) :
    MemLp (momentumWave time) 2 volume := by
  have formula : momentumWave time = fun position : Real =>
      Complex.I * (position : Complex) * wave time position :=
    funext (the_momentum_operator_uses_the_actual_spatial_derivative time)
  have measurable : AEStronglyMeasurable (momentumWave time) volume := by
    rw [formula]
    unfold wave amplitude phaseFactor phase
    fun_prop
  apply (memLp_two_iff_integrable_sq_norm measurable).mpr
  have weighted := the_born_position_second_moment_is_finite
  rw [gaussianReal_of_var_ne_zero _ (by norm_num)] at weighted
  have density := (integrable_withDensity_iff (measurable_gaussianPDF 0 (1 / 2))
    (ae_of_all _ (fun _ => gaussianPDF_lt_top))).mp weighted
  simpa only [← Complex.normSq_eq_norm_sq,
    the_momentum_norm_square_is_position_square_times_born_density,
    gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _)] using density

theorem the_operator_kinetic_expectation_is_one_quarter (time : Real) :
    operatorKineticExpectation time = 1 / 4 := by
  have weighted := the_born_position_second_moment_is_one_half
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)] at weighted
  simp only [smul_eq_mul, mul_comm (gaussianPDFReal 0 (1 / 2) _)] at weighted
  simp only [operatorKineticExpectation,
    the_momentum_norm_square_is_position_square_times_born_density, weighted]
  norm_num

theorem the_guiding_kinetic_expectation_is_zero (time : Real) :
    guidingKineticExpectation time = 0 := by
  simp [guidingKineticExpectation, the_actual_guidance_velocity_vanishes]

theorem the_quantum_potential_has_a_finite_nonzero_born_average (time : Real) :
    Integrable quantumPotential (GuidedDensityTransport.bornMeasure volume (wave time)) ∧
      (∫ position, quantumPotential position
        ∂GuidedDensityTransport.bornMeasure volume (wave time)) = 1 / 4 := by
  have potential : quantumPotential = fun position => (1 - position ^ 2) / 2 :=
    funext the_quantum_potential_uses_the_same_actual_wave_amplitude
  rw [the_actual_born_measure_is_the_stationary_gaussian, potential]
  refine ⟨((integrable_const 1).sub the_born_position_second_moment_is_finite).div_const 2, ?_⟩
  rw [integral_div, integral_sub (integrable_const 1) the_born_position_second_moment_is_finite,
    integral_const, the_born_position_second_moment_is_one_half]
  norm_num

theorem kinetic_disagreement_is_compatible_with_equal_total_energy (time : Real) :
    operatorKineticExpectation time ≠ guidingKineticExpectation time ∧
      operatorKineticExpectation time = guidingKineticExpectation time +
        (∫ position, quantumPotential position
          ∂GuidedDensityTransport.bornMeasure volume (wave time)) ∧
      (∫ position, guidanceVelocity time position ^ 2 / 2 + position ^ 2 / 2 +
        quantumPotential position ∂GuidedDensityTransport.bornMeasure volume (wave time)) =
          energy time ∧
      operatorKineticExpectation time +
        (∫ position : Real, position ^ 2 / 2
          ∂GuidedDensityTransport.bornMeasure volume (wave time)) = energy time := by
  have total : (fun position => guidanceVelocity time position ^ 2 / 2 +
      position ^ 2 / 2 + quantumPotential position) = fun _ : Real => (1 / 2 : Real) := by
    funext position
    rw [the_actual_guidance_velocity_vanishes,
      the_quantum_potential_uses_the_same_actual_wave_amplitude]
    ring
  rw [the_operator_kinetic_expectation_is_one_quarter,
    the_guiding_kinetic_expectation_is_zero,
    (the_quantum_potential_has_a_finite_nonzero_born_average time).2,
    total, the_actual_born_measure_is_the_stationary_gaussian,
    integral_const, integral_div, the_born_position_second_moment_is_one_half,
    the_actual_phase_has_positive_stationary_energy]
  norm_num

theorem the_operator_assignment_has_a_complete_representation_instance (time : Real) :
    kineticInterpretation.AssignedRepresentedValueAt time time () () (1 / 4) (1 / 4) () () := by
  exact ⟨⟨True.intro, True.intro, rfl, True.intro⟩,
    (the_operator_kinetic_expectation_is_one_quarter time).symm, rfl⟩

theorem the_operator_assignment_is_not_the_actual_guiding_kinetic_value (time : Real) :
    kineticInterpretation.AssignedRepresentedValueAt time time () () (1 / 4) (1 / 4) () () ∧
      ¬kineticInterpretation.physicallyHasValueAt () time () (1 / 4) () := by
  refine ⟨the_operator_assignment_has_a_complete_representation_instance time, ?_⟩
  change ¬(1 / 4 : Real) = guidingKineticExpectation time
  rw [the_guiding_kinetic_expectation_is_zero]
  norm_num

theorem the_direct_kinetic_interpretation_is_actively_unfaithful :
    kineticInterpretation.UnfaithfullyRepresentsAt () () () () :=
  ⟨0, 0, 1 / 4, 1 / 4, the_operator_assignment_is_not_the_actual_guiding_kinetic_value 0⟩

theorem the_philosophy_library_rejects_direct_kinetic_identification :
    kineticInterpretation.ValueBearingRepresentationAt () () () () ∧
      ¬kineticInterpretation.FaithfullyRepresentsAt () () () () :=
  ⟨⟨0, 0, 1 / 4, 1 / 4, the_operator_assignment_has_a_complete_representation_instance 0⟩,
    unfaithful_representation_refutes_faithfulness kineticInterpretation () () () ()
      the_direct_kinetic_interpretation_is_actively_unfaithful⟩

end
end BohmObservableChallenges
