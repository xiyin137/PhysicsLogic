import PhysicsLogic.Papers.LeeYang1952.SpinGasDictionary

/-!
# Field Reversal of the Finite Ensemble

Part II, p. 413, equation (21), the following even/odd argument, and footnote 8.
Complementing every spin preserves unlike bonds and reverses the field term.
The same permutation acts on the full normalized ensemble, not on each state
as a fixed point. No ferromagnetic sign assumption or phase transition is used.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace PhysicsLogic.Papers.LeeYang1952.SpinReversal

open SpinGasDictionary
open scoped BigOperators

universe u
variable {Site : Type u} [Fintype Site] [DecidableEq Site]

def reversedField (model : FiniteModel Site) : FiniteModel Site :=
  { model with field := -model.field }

omit [DecidableEq Site] in
theorem reversing_the_field_preserves_the_physical_domain (model : FiniteModel Site)
    (physical : model.PhysicalDomain) : (reversedField model).PhysicalDomain := physical

omit [Fintype Site] [DecidableEq Site] in
theorem configuration_reversal_negates_each_spin (spin : Configuration Site) (site : Site) :
    spinValue (configurationEquivalence spin) site = -spinValue spin site := by
  cases value : spin site <;> norm_num [spinValue, configurationEquivalence, spinToGas, value]

omit [DecidableEq Site] in
theorem configuration_reversal_negates_the_total_spin (spin : Configuration Site) :
    FiniteModel.spinSum (configurationEquivalence spin) = -FiniteModel.spinSum spin := by
  simp only [FiniteModel.spinSum, configuration_reversal_negates_each_spin, Finset.sum_neg_distrib]

omit [DecidableEq Site] in
theorem simultaneous_field_and_spin_reversal_preserves_energy (model : FiniteModel Site)
    (spin : Configuration Site) :
    (reversedField model).spinEnergy (configurationEquivalence spin) = model.spinEnergy spin := by
  simp only [FiniteModel.spinEnergy, configuration_reversal_negates_the_total_spin]
  simp [reversedField, configurationEquivalence, spinToGas]

omit [DecidableEq Site] in
theorem reversed_configurations_have_the_same_boltzmann_weight (model : FiniteModel Site)
    (spin : Configuration Site) :
    (reversedField model).spinWeight (configurationEquivalence spin) = model.spinWeight spin := by
  change Real.exp (-(reversedField model).spinEnergy (configurationEquivalence spin) /
    model.thermalEnergy) = Real.exp (-model.spinEnergy spin / model.thermalEnergy)
  rw [simultaneous_field_and_spin_reversal_preserves_energy]

theorem the_finite_partition_function_is_even_in_field (model : FiniteModel Site) :
    (reversedField model).spinPartition = model.spinPartition := by
  rw [FiniteModel.spinPartition, ← Equiv.sum_comp (configurationEquivalence (Site := Site))]
  simp only [reversed_configurations_have_the_same_boltzmann_weight, FiniteModel.spinPartition]

theorem every_finite_observable_transports_under_field_reversal (model : FiniteModel Site)
    (observable : Configuration Site → ℝ) :
    (reversedField model).spinExpectation observable =
      model.spinExpectation (observable ∘ configurationEquivalence) := by
  rw [FiniteModel.spinExpectation,
    ← Equiv.sum_comp (configurationEquivalence (Site := Site))]
  simp only [reversed_configurations_have_the_same_boltzmann_weight,
    the_finite_partition_function_is_even_in_field, FiniteModel.spinExpectation,
    Function.comp_apply]

theorem finite_magnetization_is_odd_in_field (model : FiniteModel Site) :
    (reversedField model).magnetization = -model.magnetization := by
  rw [FiniteModel.magnetization, every_finite_observable_transports_under_field_reversal]
  simp only [FiniteModel.magnetization, FiniteModel.spinExpectation, Function.comp_apply,
    configuration_reversal_negates_the_total_spin, neg_div, mul_neg, Finset.sum_neg_distrib]

theorem finite_free_energy_is_even_in_field (model : FiniteModel Site) :
    (reversedField model).freeEnergyPerSite = model.freeEnergyPerSite := by
  change -(model.thermalEnergy / Fintype.card Site) * Real.log (reversedField model).spinPartition = _
  rw [the_finite_partition_function_is_even_in_field]
  rfl

theorem finite_zero_field_magnetization_vanishes (model : FiniteModel Site)
    (zero : model.field = 0) : model.magnetization = 0 := by
  have fixed : reversedField model = model := by
    cases model
    simp_all [reversedField]
  have odd := finite_magnetization_is_odd_in_field model
  rw [fixed] at odd
  linarith

theorem reversed_field_densities_are_complementary (model : FiniteModel Site)
    (physical : model.PhysicalDomain) :
    (reversedField model).density + model.density = 1 := by
  rw [(reversedField model).density_is_one_minus_magnetization_over_two physical,
    model.density_is_one_minus_magnetization_over_two physical,
    finite_magnetization_is_odd_in_field]
  ring

theorem reversed_field_pressure_retains_the_linear_offset (model : FiniteModel Site)
    (physical : model.PhysicalDomain) :
    (reversedField model).pressure = model.pressure + 2 * model.field := by
  rw [(reversedField model).pressure_is_minus_free_energy_minus_field physical,
    model.pressure_is_minus_free_energy_minus_field physical,
    finite_free_energy_is_even_in_field]
  simp only [reversedField]
  ring

open Filter Topology

theorem opposite_fields_have_reciprocal_normalized_activities
    (parameters : ActivityCoordinates.Parameters) (field : ℝ) :
    parameters.normalizedActivity field * parameters.normalizedActivity (-field) = 1 := by
  unfold ActivityCoordinates.Parameters.normalizedActivity
  rw [← Real.exp_add]
  rw [show -2 * field / parameters.thermalEnergy + -2 * -field / parameters.thermalEnergy = 0 by ring,
    Real.exp_zero]

theorem opposite_fields_have_scaled_reciprocal_gas_fugacities
    (parameters : ActivityCoordinates.Parameters) (field : ℝ) :
    parameters.gasFugacity field * parameters.gasFugacity (-field) =
      parameters.fugacityScale ^ 2 := by
  rw [ActivityCoordinates.field_formulas_give_the_activity_rescaling,
    ActivityCoordinates.field_formulas_give_the_activity_rescaling]
  calc
    _ = parameters.fugacityScale ^ 2 *
        (parameters.normalizedActivity field * parameters.normalizedActivity (-field)) := by ring
    _ = _ := by rw [opposite_fields_have_reciprocal_normalized_activities, mul_one]

theorem field_reversal_moves_fugacity_above_the_scale_below_it
    (parameters : ActivityCoordinates.Parameters) (field : ℝ)
    (above : parameters.fugacityScale < parameters.gasFugacity field) :
    parameters.gasFugacity (-field) < parameters.fugacityScale := by
  have identity := opposite_fields_have_scaled_reciprocal_gas_fugacities parameters field
  have scale := ActivityCoordinates.fugacity_scale_is_positive parameters
  by_contra notBelow
  have below := le_of_not_gt notBelow
  nlinarith

theorem finite_field_reversal_makes_the_thermodynamic_free_energy_even {Size : Type*}
    (family : ThermodynamicFamily Size) (physical : family.PhysicalDomain)
    (calculation : family.FreeEnergyLimitCalculation) (field : ℝ) :
    family.freeEnergyLimit (-field) = family.freeEnergyLimit field := by
  letI : family.sizeFilter.NeBot := physical.1
  have reversed := calculation (-field)
  have identity : (fun size => (family.model (-field) size).freeEnergyPerSite) =
      (fun size => (family.model field size).freeEnergyPerSite) := by
    funext size
    exact finite_free_energy_is_even_in_field (family.model field size)
  rw [identity] at reversed
  exact tendsto_nhds_unique reversed (calculation field)

theorem the_limiting_gas_pressure_retains_the_field_offset {Size : Type*}
    (family : ThermodynamicFamily Size) (physical : family.PhysicalDomain)
    (calculation : family.FreeEnergyLimitCalculation) (field : ℝ) :
    family.pressureLimit (-field) = family.pressureLimit field + 2 * field := by
  unfold ThermodynamicFamily.pressureLimit
  rw [finite_field_reversal_makes_the_thermodynamic_free_energy_even family physical calculation]
  ring

namespace Countermodels

noncomputable def coupledPair : FiniteModel (Fin 2) where
  bonds := {(0, 1)}
  bondEnergy := fun _ => 1
  field := 0
  thermalEnergy := 2

theorem a_symmetric_finite_ensemble_does_not_fix_each_configuration :
    coupledPair.PhysicalDomain ∧ coupledPair.magnetization = 0 ∧
    FiniteModel.spinSum (fun _ : Fin 2 => true) = 2 ∧
    ¬configurationEquivalence (fun _ : Fin 2 => true) = (fun _ => true) := by
  refine ⟨by norm_num [coupledPair, FiniteModel.PhysicalDomain],
    finite_zero_field_magnetization_vanishes coupledPair rfl,
    by norm_num [FiniteModel.spinSum, spinValue], ?_⟩
  intro fixed
  have atSite := congrFun fixed 0
  simp [configurationEquivalence, spinToGas] at atSite

end Countermodels

end PhysicsLogic.Papers.LeeYang1952.SpinReversal
