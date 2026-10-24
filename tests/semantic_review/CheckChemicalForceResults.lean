import PhysicsLogic.Papers.Onsager1931

open PhysicsLogic.Papers.Onsager1931
open ChemicalTriangleFormulaReadout ReciprocalRelationsFramework.Countermodels

universe u
variable {Process : Type u}

example : ∀ r : ChemicalTriangleFormulaReadout Process, r.FormulaDomainAt → ∀ da db dc : ℝ,
    HasDerivAt (fun t => r.idealFreeEnergyAt (r.amountAValue + t * da) (r.amountBValue + t * db) (r.amountCValue + t * dc))
      (r.gasConstantValue * r.temperatureValue *
        ((Real.log (r.amountAValue / r.equilibriumAmountAValue) + 1) * da +
         (Real.log (r.amountBValue / r.equilibriumAmountBValue) + 1) * db +
         (Real.log (r.amountCValue / r.equilibriumAmountCValue) + 1) * dc)) 0 :=
  actual_free_energy_derivative_includes_the_number_change

example : ∀ r : ChemicalTriangleFormulaReadout Process, r.FormulaDomainAt → ∀ da db dc : ℝ, da + db + dc = 0 →
    HasDerivAt (fun t => r.idealFreeEnergyAt (r.amountAValue + t * da) (r.amountBValue + t * db) (r.amountCValue + t * dc))
      (r.gasConstantValue * r.temperatureValue *
        (Real.log (r.amountAValue / r.equilibriumAmountAValue) * da +
         Real.log (r.amountBValue / r.equilibriumAmountBValue) * db +
         Real.log (r.amountCValue / r.equilibriumAmountCValue) * dc)) 0 :=
  fixed_number_variations_remove_the_common_chemical_potential

example : ∀ r : ChemicalTriangleFormulaReadout Process, r.FormulaDomainAt → ∀ da db dc : ℝ,
    HasDerivAt (fun t => r.idealFreeEnergyAt (r.amountAValue + t * da) (r.amountBValue + t * db) (r.amountCValue + t * dc))
      (r.gasConstantValue * r.temperatureValue *
        (Real.log (r.amountAValue / r.equilibriumAmountAValue) * da +
         Real.log (r.amountBValue / r.equilibriumAmountBValue) * db +
         Real.log (r.amountCValue / r.equilibriumAmountCValue) * dc)) 0 ↔ da + db + dc = 0 :=
  the_logarithmic_derivative_formula_is_exact_iff_total_variation_vanishes

example : ∀ r : ChemicalTriangleFormulaReadout Process, r.EquationThreeEightAt →
    r.displacementAValue + r.displacementBValue + r.displacementCValue = 0 :=
  equation_three_eight_retains_the_conserved_displacement

example : ∀ r : ChemicalTriangleFormulaReadout Process, r.SourceFormulaAt → ∀ da db dc : ℝ, da + db + dc = 0 →
    HasDerivAt (fun t => r.idealFreeEnergyAt (r.amountAValue + t * da) (r.amountBValue + t * db) (r.amountCValue + t * dc))
      (r.freeEnergyVariationValueAt da db dc) 0 := source_chemical_variation_is_the_actual_constrained_derivative

example : ∀ r : ChemicalTriangleFormulaReadout Process, ∀ a b c : ℝ,
    (∀ da db dc : ℝ, da + db + dc = 0 → -(r.forceAValue * da) - r.forceBValue * db - r.forceCValue * dc =
      -(a * da) - b * db - c * dc) ↔
      ∃ offset : ℝ, a = r.forceAValue + offset ∧ b = r.forceBValue + offset ∧ c = r.forceCValue + offset :=
  forces_agree_on_conserved_variations_iff_they_differ_by_a_common_shift

example : ∀ r : ChemicalTriangleFormulaReadout Process, r.EquationThreeEightAt → ∀ offset : ℝ,
    ({ r with
        forceAValue := r.forceAValue + offset
        forceBValue := r.forceBValue + offset
        forceCValue := r.forceCValue + offset } : ChemicalTriangleFormulaReadout Process).EquationThreeEightAt :=
  a_common_force_shift_preserves_equation_three_eight

example : PositiveChemicalRateLaw equilibriumChemicalTriangleFormula ∧ equilibriumChemicalTriangleFormula.SourceFormulaAt :=
  the_positive_chemical_reference_realizes_the_constrained_source_formulas

example : equilibriumChemicalTriangleFormula.SourceFormulaAt ∧
    HasDerivAt (fun t => equilibriumChemicalTriangleFormula.idealFreeEnergyAt (1 + t) 1 1) 1 0 ∧
    equilibriumChemicalTriangleFormula.freeEnergyVariationValueAt 1 0 0 = 0 ∧
    ¬HasDerivAt (fun t => equilibriumChemicalTriangleFormula.idealFreeEnergyAt (1 + t) 1 1)
      (equilibriumChemicalTriangleFormula.freeEnergyVariationValueAt 1 0 0) 0 :=
  changing_total_amount_is_not_the_fixed_number_variation

example : ({ equilibriumChemicalTriangleFormula with
        forceAValue := 1
        forceBValue := 1
        forceCValue := 1 } : ChemicalTriangleFormulaReadout Unit).EquationThreeEightAt ∧
    ¬({ equilibriumChemicalTriangleFormula with
        forceAValue := 1
        forceBValue := 1
        forceCValue := 1 } : ChemicalTriangleFormulaReadout Unit).EquationThreeNineAt :=
  constrained_variations_do_not_select_the_absolute_logarithmic_forces

example : ∀ r : ChemicalTriangleFormulaReadout Process, r.SourceFormulaAt →
    r.EquationThreeSevenAt ∧ r.EquationThreeEightAt ∧ r.EquationThreeNineAt ∧ r.EquationThreeTenAt :=
  source_formula_retains_equations_three_seven_through_three_ten

example : ∀ r : ChemicalTriangleFormulaReadout Process, r.EquationThreeTenAt →
    r.displacementRateAValue + r.displacementRateBValue + r.displacementRateCValue = 0 :=
  equation_three_ten_conserves_total_displacement_rate

example : PositiveChemicalRateLaw wrongChemicalTriangleFormula ∧ ¬wrongChemicalTriangleFormula.SourceFormulaAt :=
  a_named_chemical_rate_law_does_not_supply_equations_three_seven_through_three_ten

example : ∀ r : ChemicalTriangleFormulaReadout Process, ∀ n x : ℝ, 0 < n →
    HasDerivAt (fun t => r.logarithmicForceAt (n + t * x) n) (r.linearizedForceAt x n) 0 :=
  the_logarithmic_force_has_the_printed_first_order_expansion

example : ∀ r : ChemicalTriangleFormulaReadout Process, r.FormulaDomainAt →
    (r.EquationThreeNineAt ↔
      r.forceAValue = r.logarithmicForceAt r.amountAValue r.equilibriumAmountAValue ∧
      r.forceBValue = r.logarithmicForceAt r.amountBValue r.equilibriumAmountBValue ∧
      r.forceCValue = r.logarithmicForceAt r.amountCValue r.equilibriumAmountCValue) :=
  equation_three_nine_is_the_calibrated_logarithmic_force

example : ∀ r : ChemicalTriangleFormulaReadout Process, r.FormulaDomainAt → ∀ a b c : ℝ,
    r.forceLawRatesAt (r.linearizedForceAt a r.equilibriumAmountAValue)
      (r.linearizedForceAt b r.equilibriumAmountBValue) (r.linearizedForceAt c r.equilibriumAmountCValue) =
      r.massActionRatesAt a b c := linearized_forces_reproduce_the_mass_action_displacement_rates

example : ∀ r : ChemicalTriangleFormulaReadout Process, r.SourceFormulaAt →
    ![r.displacementRateAValue, r.displacementRateBValue, r.displacementRateCValue] =
      r.massActionRatesAt r.amountAValue r.amountBValue r.amountCValue := source_formulas_use_the_actual_mass_action_rates

example : ∀ s : ℝ, -1 < s → s < 2 →
    PositiveChemicalRateLaw (displacedChemicalTriangleFormula s) ∧
      (displacedChemicalTriangleFormula s).SourceFormulaAt := the_displaced_family_has_positive_source_data

example : ∀ s : ℝ, let r := displacedChemicalTriangleFormula s
    r.rateBAValue * r.equilibriumAmountAValue = r.rateABValue * r.equilibriumAmountBValue ∧
    r.rateCBValue * r.equilibriumAmountBValue = r.rateBCValue * r.equilibriumAmountCValue ∧
    r.rateACValue * r.equilibriumAmountCValue = r.rateCAValue * r.equilibriumAmountAValue :=
  the_displaced_family_keeps_a_detailed_balanced_reference

example : ∀ s : ℝ, -1 < s → s < 2 → let r := displacedChemicalTriangleFormula s
    r.massActionRatesAt r.amountAValue r.amountBValue r.amountCValue = ![-4 * s, 4 * s, 0] :=
  the_source_rate_law_reproduces_the_actual_displaced_kinetics

example : ∀ s : ℝ, -1 < s → s < 2 → let r := displacedChemicalTriangleFormula s
    r.forceLawRatesAt r.forceAValue r.forceBValue r.forceCValue 2 = Real.log ((1 + s) * ((2 - s) / 2) ^ 2) :=
  substituting_exact_forces_leaves_a_computed_rate_residual

example : ∀ s : ℝ, 0 < s → s < 2 → let r := displacedChemicalTriangleFormula s
    r.forceLawRatesAt r.forceAValue r.forceBValue r.forceCValue 2 < 0 :=
  the_exact_force_substitution_error_is_strict_at_positive_displacement

example : (displacedChemicalTriangleFormula 0).forceLawRatesAt
      (displacedChemicalTriangleFormula 0).forceAValue (displacedChemicalTriangleFormula 0).forceBValue
      (displacedChemicalTriangleFormula 0).forceCValue 2 = 0 ∧
    HasDerivAt (fun s => let r := displacedChemicalTriangleFormula s
      r.forceLawRatesAt r.forceAValue r.forceBValue r.forceCValue 2) 0 0 :=
  the_exact_force_substitution_still_agrees_to_first_order

example : ∀ tolerance : ℝ, 0 < tolerance → ∃ s : ℝ, 0 < s ∧ s < tolerance ∧
    PositiveChemicalRateLaw (displacedChemicalTriangleFormula s) ∧
    (displacedChemicalTriangleFormula s).SourceFormulaAt ∧
    (displacedChemicalTriangleFormula s).massActionRatesAt (1 + s) (2 - s) 1 2 = 0 ∧
    (displacedChemicalTriangleFormula s).forceLawRatesAt
      (displacedChemicalTriangleFormula s).forceAValue (displacedChemicalTriangleFormula s).forceBValue
      (displacedChemicalTriangleFormula s).forceCValue 2 < 0 :=
  arbitrarily_small_displacements_do_not_make_the_linearized_substitution_exact

example : ∀ r : ChemicalTriangleFormulaReadout Process, ∀ n x : ℝ,
    0 < r.gasConstantValue → 0 < r.temperatureValue → 0 < n → |x / n| ≤ 1 / 2 →
    |r.logarithmicForceAt (n + x) n - r.linearizedForceAt x n| ≤
      2 * (r.gasConstantValue * r.temperatureValue) * (x / n) ^ 2 :=
  the_logarithmic_force_error_is_quadratic_in_relative_displacement

example : ∀ r : ChemicalTriangleFormulaReadout Process, ∀ n x : ℝ,
    0 < r.gasConstantValue → 0 < r.temperatureValue → 0 < n → |x / n| ≤ 1 / 2 →
    |r.logarithmicForceAt (n + x) n - r.linearizedForceAt x n| ≤
      2 * |x / n| * |r.linearizedForceAt x n| := relative_displacement_controls_relative_force_error

example : ∀ r : ChemicalTriangleFormulaReadout Process, ∀ tolerance : ℝ,
    0 < tolerance → 0 < r.gasConstantValue → 0 < r.temperatureValue →
    0 < min (1 / 2) (tolerance / 2) ∧
      ∀ n x : ℝ, 0 < n → |x / n| ≤ min (1 / 2) (tolerance / 2) →
        0 < n + x ∧ |r.logarithmicForceAt (n + x) n - r.linearizedForceAt x n| ≤
          tolerance * |r.linearizedForceAt x n| :=
  a_relative_displacement_cutoff_gives_a_uniform_force_error_tolerance

example : ∀ cutoff : ℝ, 0 < cutoff → ∃ n x : ℝ, 0 < n ∧ 0 < x ∧ x < cutoff ∧
    0 < n + x ∧ x / n = 1 ∧
    |equilibriumChemicalTriangleFormula.logarithmicForceAt (n + x) n -
      equilibriumChemicalTriangleFormula.linearizedForceAt x n| = 1 - Real.log 2 ∧
    0 < 1 - Real.log 2 := absolute_displacement_does_not_control_the_force_error_uniformly

#print axioms actual_free_energy_derivative_includes_the_number_change
#print axioms the_logarithmic_force_error_is_quadratic_in_relative_displacement
#print axioms a_relative_displacement_cutoff_gives_a_uniform_force_error_tolerance
#print axioms absolute_displacement_does_not_control_the_force_error_uniformly
#print axioms source_chemical_variation_is_the_actual_constrained_derivative
#print axioms forces_agree_on_conserved_variations_iff_they_differ_by_a_common_shift
#print axioms changing_total_amount_is_not_the_fixed_number_variation
#print axioms the_logarithmic_force_has_the_printed_first_order_expansion
#print axioms source_formulas_use_the_actual_mass_action_rates
#print axioms the_exact_force_substitution_still_agrees_to_first_order
#print axioms arbitrarily_small_displacements_do_not_make_the_linearized_substitution_exact
