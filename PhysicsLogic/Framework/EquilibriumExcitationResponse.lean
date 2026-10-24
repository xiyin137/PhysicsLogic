import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# Equilibrium Excitation Current Response

One energy, momentum geometry, and measure define both the equilibrium
occupation and the velocity-dependent momentum current. Differentiation
under the integral and tensor isotropy remain explicit mathematical inputs.
A positive weighted momentum moment makes the physical response nonvacuous.
The domain is positive-energy excitations at zero chemical potential, not
a general finite-density Fermi gas with occupied negative-energy modes.

Landau 1941 uses Bose phonons and a separate classical roton approximation;
Feynman 1954 uses Bose occupations with number-current normalization.
Microscopic realization, approximation validity, and physical unit conversion
remain obligations of the paper-local models.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open MeasureTheory

universe u

inductive ExcitationStatistics where
  | bose
  | boltzmann
  | fermi
deriving DecidableEq

namespace ExcitationStatistics

def shift : ExcitationStatistics -> Real
  | .bose => 1
  | .boltzmann => 0
  | .fermi => -1

theorem shift_le_one (statistics : ExcitationStatistics) : statistics.shift ≤ 1 := by
  cases statistics <;> norm_num [shift]

theorem neg_one_le_shift (statistics : ExcitationStatistics) : -1 ≤ statistics.shift := by
  cases statistics <;> norm_num [shift]

end ExcitationStatistics

/-- Equilibrium excitation data. The normalization fixes the units of the
momentum current; a paper must supply its own volume or mass conversion. -/
structure EquilibriumExcitationData (Momentum : Type u) [MeasurableSpace Momentum] where
  statistics : ExcitationStatistics
  inverseTemperature : Real
  currentNormalization : Real
  momentumMeasure : Measure Momentum
  excitationEnergy : Momentum -> Real
  momentumComponent : Fin 3 -> Momentum -> Real

namespace EquilibriumExcitationData

variable {Momentum : Type u} [MeasurableSpace Momentum]

noncomputable def occupation (data : EquilibriumExcitationData Momentum) (p : Momentum) : Real :=
  (Real.exp (data.inverseTemperature * data.excitationEnergy p) - data.statistics.shift)⁻¹

noncomputable def movingOccupation (data : EquilibriumExcitationData Momentum)
    (axis : Fin 3) (velocity : Real) (p : Momentum) : Real :=
  (Real.exp (data.inverseTemperature *
    (data.excitationEnergy p - data.momentumComponent axis p * velocity)) -
      data.statistics.shift)⁻¹

def momentumSquared (data : EquilibriumExcitationData Momentum) (p : Momentum) : Real :=
  ∑ axis, data.momentumComponent axis p ^ 2

noncomputable def responseWeight (data : EquilibriumExcitationData Momentum) (p : Momentum) : Real :=
  Real.exp (data.inverseTemperature * data.excitationEnergy p) * data.occupation p ^ 2

noncomputable def modeResponse (data : EquilibriumExcitationData Momentum)
    (axis driftAxis : Fin 3) (p : Momentum) : Real :=
  data.inverseTemperature *
    (data.momentumComponent axis p * data.momentumComponent driftAxis p * data.responseWeight p)

noncomputable def current (data : EquilibriumExcitationData Momentum)
    (axis driftAxis : Fin 3) (velocity : Real) : Real :=
  (∫ p, data.momentumComponent axis p * data.movingOccupation driftAxis velocity p
    ∂data.momentumMeasure) / data.currentNormalization

noncomputable def weightedMomentumMoment (data : EquilibriumExcitationData Momentum) : Real :=
  ∫ p, data.momentumSquared p * data.responseWeight p ∂data.momentumMeasure

noncomputable def responseDensity (data : EquilibriumExcitationData Momentum) : Real :=
  data.inverseTemperature / (3 * data.currentNormalization) * data.weightedMomentumMoment

def CalculationDomainAt (data : EquilibriumExcitationData Momentum) : Prop :=
  0 < data.inverseTemperature /\ 0 < data.currentNormalization /\
    (∀ᵐ p ∂data.momentumMeasure, 0 < data.excitationEnergy p) /\
      Integrable (fun p => data.momentumSquared p * data.responseWeight p) data.momentumMeasure /\
        ∀ axis driftAxis, Integrable (fun p =>
          data.momentumComponent axis p * data.momentumComponent driftAxis p * data.responseWeight p)
          data.momentumMeasure

def DifferentiationUnderIntegralAt (data : EquilibriumExcitationData Momentum) : Prop :=
  ∀ axis driftAxis, HasDerivAt
    (fun velocity => ∫ p, data.momentumComponent axis p *
      data.movingOccupation driftAxis velocity p ∂data.momentumMeasure)
    (∫ p, data.modeResponse axis driftAxis p ∂data.momentumMeasure) 0

def IsotropicResponseIntegralAt (data : EquilibriumExcitationData Momentum) : Prop :=
  ∀ axis driftAxis, (∫ p,
      data.momentumComponent axis p * data.momentumComponent driftAxis p * data.responseWeight p
        ∂data.momentumMeasure) =
    if axis = driftAxis then data.weightedMomentumMoment / 3 else 0

def NonvacuousCalculationInputsAt (data : EquilibriumExcitationData Momentum) : Prop :=
  data.CalculationDomainAt /\ data.DifferentiationUnderIntegralAt /\
    data.IsotropicResponseIntegralAt /\ 0 < data.weightedMomentumMoment

def NonvacuousEquilibriumExcitationResponse (data : EquilibriumExcitationData Momentum) : Prop :=
  data.CalculationDomainAt /\ 0 < data.responseDensity /\
    ∀ axis driftAxis, HasDerivAt (data.current axis driftAxis)
      (if axis = driftAxis then data.responseDensity else 0) 0

theorem the_response_weight_retains_the_statistics
    (data : EquilibriumExcitationData Momentum) (p : Momentum) :
    data.responseWeight p =
      data.occupation p * (1 + data.statistics.shift * data.occupation p) := by
  dsimp [responseWeight, occupation]
  by_cases zero : Real.exp (data.inverseTemperature * data.excitationEnergy p) - data.statistics.shift = 0
  · simp [zero]
  · field_simp [zero]
    ring

theorem each_mode_has_the_actual_momentum_current_derivative
    (data : EquilibriumExcitationData Momentum) (axis driftAxis : Fin 3) (p : Momentum)
    (positiveBeta : 0 < data.inverseTemperature) (positiveEnergy : 0 < data.excitationEnergy p) :
    HasDerivAt (fun velocity =>
      data.momentumComponent axis p * data.movingOccupation driftAxis velocity p)
      (data.modeResponse axis driftAxis p) 0 := by
  have exponentialPositive : 1 < Real.exp (data.inverseTemperature * data.excitationEnergy p) :=
    Real.one_lt_exp_iff.mpr (mul_pos positiveBeta positiveEnergy)
  have denominator :
      Real.exp (data.inverseTemperature * data.excitationEnergy p) - data.statistics.shift ≠ 0 :=
    ne_of_gt (sub_pos.mpr (lt_of_le_of_lt data.statistics.shift_le_one exponentialPositive))
  have exponent := (((hasDerivAt_id (0 : Real)).const_mul
    (data.momentumComponent driftAxis p)).const_sub
      (data.excitationEnergy p)).const_mul data.inverseTemperature
  have exponential := (Real.hasDerivAt_exp _).comp 0 exponent
  have inverse := (exponential.sub_const data.statistics.shift).inv (by simpa using denominator)
  have calculation := inverse.const_mul (data.momentumComponent axis p)
  convert calculation using 1
  dsimp [modeResponse, responseWeight, occupation]
  simp only [mul_zero, sub_zero]
  field_simp [denominator]

theorem differentiation_and_isotropy_derive_the_actual_response
    (data : EquilibriumExcitationData Momentum)
    (domain : data.CalculationDomainAt)
    (differentiate : data.DifferentiationUnderIntegralAt)
    (isotropy : data.IsotropicResponseIntegralAt) (axis driftAxis : Fin 3) :
    HasDerivAt (data.current axis driftAxis)
      (if axis = driftAxis then data.responseDensity else 0) 0 := by
  have calculation := (differentiate axis driftAxis).div_const data.currentNormalization
  have integral : (∫ p, data.modeResponse axis driftAxis p ∂data.momentumMeasure) =
      data.inverseTemperature *
        (if axis = driftAxis then data.weightedMomentumMoment / 3 else 0) := by
    calc
      _ = data.inverseTemperature * (∫ p,
          data.momentumComponent axis p * data.momentumComponent driftAxis p * data.responseWeight p
            ∂data.momentumMeasure) := integral_const_mul _ _
      _ = _ := by rw [isotropy axis driftAxis]
  rw [integral] at calculation
  convert calculation using 1
  dsimp [responseDensity]
  split_ifs
  · field_simp [ne_of_gt domain.2.1]
  · simp

theorem the_momentum_calculation_realizes_a_nonvacuous_response
    (data : EquilibriumExcitationData Momentum) (inputs : data.NonvacuousCalculationInputsAt) :
    data.NonvacuousEquilibriumExcitationResponse := by
  refine ⟨inputs.1, ?_, ?_⟩
  · exact mul_pos
      (div_pos inputs.1.1 (mul_pos (by norm_num) inputs.1.2.1)) inputs.2.2.2
  · exact data.differentiation_and_isotropy_derive_the_actual_response
      inputs.1 inputs.2.1 inputs.2.2.1

theorem a_nonvacuous_response_has_a_nonzero_diagonal_derivative
    (data : EquilibriumExcitationData Momentum)
    (response : data.NonvacuousEquilibriumExcitationResponse) (axis : Fin 3) :
    0 < deriv (data.current axis axis) 0 := by
  rw [(response.2.2 axis axis).deriv]
  simpa using response.2.1

namespace Countermodels

abbrev SixDirections := Fin 3 × Bool

noncomputable def sixDirectionGas (statistics : ExcitationStatistics) : EquilibriumExcitationData SixDirections where
  statistics := statistics
  inverseTemperature := 1
  currentNormalization := 1
  momentumMeasure := Measure.count
  excitationEnergy := fun _ => Real.log 2
  momentumComponent := fun axis mode =>
    if axis = mode.1 then (if mode.2 then 1 else -1) else 0

theorem the_six_direction_momenta_have_unit_magnitude (statistics : ExcitationStatistics) (mode : SixDirections) :
    (sixDirectionGas statistics).momentumSquared mode = 1 := by
  rcases mode with ⟨direction, sign⟩
  fin_cases direction <;> cases sign <;>
    norm_num [momentumSquared, sixDirectionGas, Fin.sum_univ_three] <;> rfl

theorem the_same_energy_has_statistics_dependent_occupations (statistics : ExcitationStatistics) (mode : SixDirections) :
    (sixDirectionGas statistics).occupation mode =
      match statistics with
      | .bose => 1
      | .boltzmann => 1 / 2
      | .fermi => 1 / 3 := by
  dsimp [occupation, sixDirectionGas]
  rw [one_mul, Real.exp_log (by norm_num)]
  cases statistics <;> norm_num [ExcitationStatistics.shift]
  rfl

theorem the_same_energy_has_statistics_dependent_response_weights (statistics : ExcitationStatistics) (mode : SixDirections) :
    (sixDirectionGas statistics).responseWeight mode =
      match statistics with
      | .bose => 2
      | .boltzmann => 1 / 2
      | .fermi => 2 / 9 := by
  rw [(sixDirectionGas statistics).the_response_weight_retains_the_statistics,
    the_same_energy_has_statistics_dependent_occupations]
  cases statistics <;> norm_num [sixDirectionGas, ExcitationStatistics.shift]

theorem every_statistics_model_has_an_actual_positive_domain (statistics : ExcitationStatistics) :
    (sixDirectionGas statistics).CalculationDomainAt := by
  refine ⟨by norm_num [sixDirectionGas], by norm_num [sixDirectionGas], ?_, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun _ => Real.log_pos (by norm_num)
  · exact Integrable.of_finite (μ := Measure.count)
  · intro axis driftAxis
    exact Integrable.of_finite (μ := Measure.count)

theorem every_statistics_model_has_actual_integral_differentiation (statistics : ExcitationStatistics) :
    (sixDirectionGas statistics).DifferentiationUnderIntegralAt := by
  intro axis driftAxis
  have calculation := HasDerivAt.fun_sum (u := (Finset.univ : Finset SixDirections))
    (fun mode _ => (sixDirectionGas statistics).each_mode_has_the_actual_momentum_current_derivative
      axis driftAxis mode (by norm_num [sixDirectionGas]) (Real.log_pos (by norm_num)))
  simpa only [sixDirectionGas, integral_count] using calculation

theorem the_six_directions_have_counting_mass_six :
    (Measure.count : Measure SixDirections).real Set.univ = 6 := by
  have calculation := integral_count (fun _ : SixDirections => (1 : Real))
  norm_num [SixDirections] at calculation
  exact calculation

theorem every_statistics_model_has_an_actual_isotropic_tensor (statistics : ExcitationStatistics) :
    (sixDirectionGas statistics).IsotropicResponseIntegralAt := by
  intro axis driftAxis
  unfold weightedMomentumMoment
  simp only [the_same_energy_has_statistics_dependent_response_weights,
    the_six_direction_momenta_have_unit_magnitude, one_mul]
  fin_cases axis <;> fin_cases driftAxis <;>
    simp [sixDirectionGas, integral_count, Fintype.sum_prod_type, Fin.sum_univ_three,
      the_six_directions_have_counting_mass_six, Fin.ext_iff] <;> ring

theorem the_momentum_moments_retain_the_statistics (statistics : ExcitationStatistics) :
    (sixDirectionGas statistics).weightedMomentumMoment =
      match statistics with
      | .bose => 12
      | .boltzmann => 3
      | .fermi => 4 / 3 := by
  unfold weightedMomentumMoment
  simp only [the_same_energy_has_statistics_dependent_response_weights,
    the_six_direction_momenta_have_unit_magnitude, one_mul]
  cases statistics <;> norm_num [sixDirectionGas, integral_count, the_six_directions_have_counting_mass_six]
  rfl

theorem every_statistics_model_has_nonvacuous_calculation_inputs (statistics : ExcitationStatistics) :
    (sixDirectionGas statistics).NonvacuousCalculationInputsAt := by
  refine ⟨every_statistics_model_has_an_actual_positive_domain statistics,
    every_statistics_model_has_actual_integral_differentiation statistics,
    every_statistics_model_has_an_actual_isotropic_tensor statistics, ?_⟩
  rw [the_momentum_moments_retain_the_statistics]
  cases statistics <;> norm_num

theorem every_statistics_model_realizes_the_actual_nonvacuous_response (statistics : ExcitationStatistics) :
    (sixDirectionGas statistics).NonvacuousEquilibriumExcitationResponse :=
  (sixDirectionGas statistics).the_momentum_calculation_realizes_a_nonvacuous_response
    (every_statistics_model_has_nonvacuous_calculation_inputs statistics)

theorem the_current_response_densities_distinguish_the_statistics (statistics : ExcitationStatistics) :
    (sixDirectionGas statistics).responseDensity =
      match statistics with
      | .bose => 4
      | .boltzmann => 1
      | .fermi => 4 / 9 := by
  unfold responseDensity
  rw [the_momentum_moments_retain_the_statistics]
  cases statistics <;> norm_num [sixDirectionGas]
  rfl

theorem positive_occupation_and_the_same_spectrum_do_not_determine_the_current_response :
    ((sixDirectionGas .bose).NonvacuousEquilibriumExcitationResponse /\
      (sixDirectionGas .boltzmann).NonvacuousEquilibriumExcitationResponse /\
      (sixDirectionGas .fermi).NonvacuousEquilibriumExcitationResponse) /\
    Not ((sixDirectionGas .bose).responseDensity = (sixDirectionGas .boltzmann).responseDensity) /\
    Not ((sixDirectionGas .boltzmann).responseDensity = (sixDirectionGas .fermi).responseDensity) := by
  refine ⟨⟨every_statistics_model_realizes_the_actual_nonvacuous_response .bose,
    every_statistics_model_realizes_the_actual_nonvacuous_response .boltzmann,
    every_statistics_model_realizes_the_actual_nonvacuous_response .fermi⟩, ?_, ?_⟩ <;>
    norm_num [the_current_response_densities_distinguish_the_statistics]

noncomputable def twiceNormalizedGas : EquilibriumExcitationData SixDirections :=
  { sixDirectionGas .bose with currentNormalization := 2 }

theorem doubled_normalization_retains_the_same_actual_calculation :
    twiceNormalizedGas.NonvacuousCalculationInputsAt := by
  have base := every_statistics_model_has_nonvacuous_calculation_inputs .bose
  refine ⟨⟨base.1.1, ?_, base.1.2.2⟩, base.2.1, base.2.2.1, base.2.2.2⟩
  norm_num [twiceNormalizedGas]

theorem doubled_normalization_halves_the_current_response :
    twiceNormalizedGas.responseDensity = 2 := by
  change (1 : Real) / (3 * 2) * (sixDirectionGas .bose).weightedMomentumMoment = 2
  rw [the_momentum_moments_retain_the_statistics]
  norm_num

theorem a_positive_response_does_not_erase_the_physical_current_normalization :
    twiceNormalizedGas.NonvacuousEquilibriumExcitationResponse /\
      Not (twiceNormalizedGas.responseDensity = (sixDirectionGas .bose).responseDensity) := by
  refine ⟨twiceNormalizedGas.the_momentum_calculation_realizes_a_nonvacuous_response
    doubled_normalization_retains_the_same_actual_calculation, ?_⟩
  rw [doubled_normalization_halves_the_current_response, the_current_response_densities_distinguish_the_statistics]
  norm_num

/-- A finite gas supported only along the first axis. Its degeneracy and
positive occupations do not make its momentum response isotropic. -/
noncomputable def anisotropicGas : EquilibriumExcitationData SixDirections :=
  { sixDirectionGas .bose with
    momentumComponent := fun axis mode => if axis = 0 then (if mode.2 then 1 else -1) else 0 }

theorem the_anisotropic_modes_have_unit_momentum (mode : SixDirections) :
    anisotropicGas.momentumSquared mode = 1 := by
  rcases mode with ⟨direction, sign⟩
  cases sign <;> norm_num [momentumSquared, anisotropicGas, Fin.sum_univ_three]
  rfl

theorem the_anisotropic_gas_retains_positive_bose_response_weights (mode : SixDirections) :
    anisotropicGas.responseWeight mode = 2 :=
  the_same_energy_has_statistics_dependent_response_weights .bose mode

theorem the_anisotropic_gas_has_an_actual_positive_domain :
    anisotropicGas.CalculationDomainAt := by
  refine ⟨by norm_num [anisotropicGas, sixDirectionGas],
    by norm_num [anisotropicGas, sixDirectionGas], ?_, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun _ => Real.log_pos (by norm_num)
  · exact Integrable.of_finite (μ := Measure.count)
  · intro axis driftAxis
    exact Integrable.of_finite (μ := Measure.count)

theorem the_anisotropic_current_has_actual_integral_differentiation :
    anisotropicGas.DifferentiationUnderIntegralAt := by
  intro axis driftAxis
  have calculation := HasDerivAt.fun_sum (u := (Finset.univ : Finset SixDirections))
    (fun mode _ => anisotropicGas.each_mode_has_the_actual_momentum_current_derivative
      axis driftAxis mode (by norm_num [anisotropicGas, sixDirectionGas]) (Real.log_pos (by norm_num)))
  simpa only [anisotropicGas, sixDirectionGas, integral_count] using calculation

theorem the_anisotropic_gas_has_a_positive_weighted_momentum_moment :
    anisotropicGas.weightedMomentumMoment = 12 := by
  unfold weightedMomentumMoment
  simp only [the_anisotropic_modes_have_unit_momentum,
    the_anisotropic_gas_retains_positive_bose_response_weights, one_mul]
  norm_num [anisotropicGas, sixDirectionGas, integral_count, the_six_directions_have_counting_mass_six]

theorem the_anisotropic_trace_average_is_not_a_directional_response :
    anisotropicGas.responseDensity = 4 := by
  unfold responseDensity
  rw [the_anisotropic_gas_has_a_positive_weighted_momentum_moment]
  norm_num [anisotropicGas, sixDirectionGas]
  rfl

theorem the_anisotropic_gas_has_actual_distinct_directional_derivatives :
    HasDerivAt (anisotropicGas.current 0 0) 12 0 /\
      HasDerivAt (anisotropicGas.current 1 1) 0 0 := by
  have x := (the_anisotropic_current_has_actual_integral_differentiation 0 0).div_const anisotropicGas.currentNormalization
  have y := (the_anisotropic_current_has_actual_integral_differentiation 1 1).div_const anisotropicGas.currentNormalization
  constructor
  · convert x using 1
    unfold modeResponse
    simp only [the_anisotropic_gas_retains_positive_bose_response_weights]
    norm_num [anisotropicGas, sixDirectionGas, integral_count, Fintype.sum_prod_type, Fin.sum_univ_three]
  · convert y using 1
    unfold modeResponse
    simp only [the_anisotropic_gas_retains_positive_bose_response_weights]
    norm_num [anisotropicGas, sixDirectionGas, integral_count, Fintype.sum_prod_type, Fin.sum_univ_three]

theorem a_positive_populated_gas_does_not_supply_tensor_isotropy :
    (anisotropicGas.CalculationDomainAt /\ anisotropicGas.DifferentiationUnderIntegralAt /\
      0 < anisotropicGas.weightedMomentumMoment) /\ Not anisotropicGas.IsotropicResponseIntegralAt := by
  refine ⟨⟨the_anisotropic_gas_has_an_actual_positive_domain,
    the_anisotropic_current_has_actual_integral_differentiation, ?_⟩, ?_⟩
  · rw [the_anisotropic_gas_has_a_positive_weighted_momentum_moment]
    norm_num
  · intro isotropy
    have wrong := anisotropicGas.differentiation_and_isotropy_derive_the_actual_response
      the_anisotropic_gas_has_an_actual_positive_domain
      the_anisotropic_current_has_actual_integral_differentiation isotropy 1 1
    rw [the_anisotropic_trace_average_is_not_a_directional_response, if_pos rfl] at wrong
    have inconsistent := wrong.unique the_anisotropic_gas_has_actual_distinct_directional_derivatives.2
    norm_num at inconsistent

theorem statistics_normalization_and_tensor_geometry_are_observable :
    (((sixDirectionGas .bose).NonvacuousEquilibriumExcitationResponse /\
      (sixDirectionGas .boltzmann).NonvacuousEquilibriumExcitationResponse /\
      (sixDirectionGas .fermi).NonvacuousEquilibriumExcitationResponse) /\
      Not ((sixDirectionGas .bose).responseDensity = (sixDirectionGas .boltzmann).responseDensity) /\
      Not ((sixDirectionGas .boltzmann).responseDensity = (sixDirectionGas .fermi).responseDensity)) /\
    (twiceNormalizedGas.NonvacuousEquilibriumExcitationResponse /\
      Not (twiceNormalizedGas.responseDensity = (sixDirectionGas .bose).responseDensity)) /\
    ((anisotropicGas.CalculationDomainAt /\ anisotropicGas.DifferentiationUnderIntegralAt /\
      0 < anisotropicGas.weightedMomentumMoment) /\ Not anisotropicGas.IsotropicResponseIntegralAt) :=
  ⟨positive_occupation_and_the_same_spectrum_do_not_determine_the_current_response,
    a_positive_response_does_not_erase_the_physical_current_normalization,
    a_positive_populated_gas_does_not_supply_tensor_isotropy⟩

end Countermodels

end EquilibriumExcitationData

end PhysicsLogic.Framework
