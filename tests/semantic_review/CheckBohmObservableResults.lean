import BohmObservableChallenges

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open PhysicsLogic.Framework
open PhysicsLogic.Papers.Bohm1952.StationaryGaussianOscillator
open BohmObservableChallenges

example : kineticInterpretation.ValueBearingRepresentationAt () () () () ∧
    ¬kineticInterpretation.FaithfullyRepresentsAt () () () () :=
  the_philosophy_library_rejects_direct_kinetic_identification

example : ∀ t : Real, MemLp (wave t) 2 volume := the_actual_wave_is_square_integrable
example : ∀ t : Real, GuidedDensityTransport.bornMeasure volume (wave t) = gaussianReal 0 (1 / 2) :=
  the_actual_born_measure_is_the_stationary_gaussian
example : ∀ t x : Real, Complex.I * deriv (fun later => wave later x) t =
    -(1 / 2 : Complex) * deriv (deriv (wave t)) x + ((x ^ 2 / 2 : Real) : Complex) * wave t x :=
  the_actual_wave_satisfies_schrodinger_evolution
example : ∀ t x : Real, guidanceVelocity t x = 0 := the_actual_guidance_velocity_vanishes

example : ∀ t x : Real, momentumWave t x = Complex.I * (x : Complex) * wave t x :=
  the_momentum_operator_uses_the_actual_spatial_derivative
example : ∀ t x : Real, Complex.normSq (momentumWave t x) = x ^ 2 * gaussianPDFReal 0 (1 / 2) x :=
  the_momentum_norm_square_is_position_square_times_born_density
example : Integrable (fun x : Real => x ^ 2) (gaussianReal 0 (1 / 2)) :=
  the_born_position_second_moment_is_finite
example : (∫ x : Real, x ^ 2 ∂gaussianReal 0 (1 / 2)) = 1 / 2 :=
  the_born_position_second_moment_is_one_half
example : ∀ t : Real, MemLp (momentumWave t) 2 volume := the_momentum_wave_is_square_integrable
example : ∀ t : Real, operatorKineticExpectation t = 1 / 4 :=
  the_operator_kinetic_expectation_is_one_quarter
example : ∀ t : Real, guidingKineticExpectation t = 0 := the_guiding_kinetic_expectation_is_zero
example : ∀ t : Real,
    Integrable quantumPotential (GuidedDensityTransport.bornMeasure volume (wave t)) ∧
      (∫ x, quantumPotential x ∂GuidedDensityTransport.bornMeasure volume (wave t)) = 1 / 4 :=
  the_quantum_potential_has_a_finite_nonzero_born_average

example : ∀ t : Real, operatorKineticExpectation t ≠ guidingKineticExpectation t ∧
    operatorKineticExpectation t = guidingKineticExpectation t +
      (∫ x, quantumPotential x ∂GuidedDensityTransport.bornMeasure volume (wave t)) ∧
    (∫ x, guidanceVelocity t x ^ 2 / 2 + x ^ 2 / 2 + quantumPotential x
      ∂GuidedDensityTransport.bornMeasure volume (wave t)) = energy t ∧
    operatorKineticExpectation t +
      (∫ x : Real, x ^ 2 / 2 ∂GuidedDensityTransport.bornMeasure volume (wave t)) = energy t :=
  kinetic_disagreement_is_compatible_with_equal_total_energy

example : ∀ t : Real,
    kineticInterpretation.AssignedRepresentedValueAt t t () () (1 / 4) (1 / 4) () () :=
  the_operator_assignment_has_a_complete_representation_instance
example : kineticInterpretation.UnfaithfullyRepresentsAt () () () () :=
  the_direct_kinetic_interpretation_is_actively_unfaithful
