import PhysicsLogic.Papers.Hubble1929

set_option autoImplicit false
noncomputable section
open PhysicsLogic.Papers.Hubble1929
open DistanceScaleCalibration
universe u
variable {Object : Type u}

example : ∀ (solar : SolarReflexReadout) (a d : Real),
    solar.atDirection (a + Real.pi) (-d) = -solar.atDirection a d :=
  SolarReflexReadout.antipodal_directions_have_opposite_solar_reflex

example : ∀ (data : Data Object) i j,
    data.rightAscension j = data.rightAscension i + Real.pi →
    data.declination j = -data.declination i → data.distance i + data.distance j ≠ 0 →
    data.coefficient = (data.observedVelocity i + data.observedVelocity j -
      ((data.radialReadout i).peculiar + (data.radialReadout j).peculiar)) /
      (data.distance i + data.distance j) :=
  an_antipodal_pair_decodes_the_coefficient_after_its_residuals_are_removed

example : ∀ (data : Data Object) i j e f,
    data.rightAscension j = data.rightAscension i + Real.pi →
    data.declination j = -data.declination i → 0 < data.distance i + data.distance j →
    |(data.radialReadout i).peculiar| ≤ e → |(data.radialReadout j).peculiar| ≤ f →
    |data.coefficient - (data.observedVelocity i + data.observedVelocity j) /
      (data.distance i + data.distance j)| ≤ (e + f) / (data.distance i + data.distance j) :=
  an_antipodal_pair_with_bounded_residuals_bounds_the_coefficient

example : ∀ (data : Data Object) i j solar coefficient,
    data.rightAscension j = data.rightAscension i + Real.pi →
    data.declination j = -data.declination i → data.distance i + data.distance j ≠ 0 →
    (({ data with solar := solar, coefficient := coefficient } : Data Object).radialReadout i).peculiar =
      (data.radialReadout i).peculiar →
    (({ data with solar := solar, coefficient := coefficient } : Data Object).radialReadout j).peculiar =
      (data.radialReadout j).peculiar → coefficient = data.coefficient :=
  an_antipodal_pair_identifies_the_coefficient_even_when_the_solar_solution_changes

example : ∀ (data : Data Object) i j,
    data.rightAscension j = data.rightAscension i → data.declination j = data.declination i →
    data.distance i - data.distance j ≠ 0 →
    data.coefficient = (data.observedVelocity i - data.observedVelocity j -
      ((data.radialReadout i).peculiar - (data.radialReadout j).peculiar)) /
      (data.distance i - data.distance j) :=
  a_same_direction_pair_at_distinct_distances_decodes_the_coefficient

example : ∀ (data : Data Object) (sample : Finset Object) tolerance distance shift,
    data.PhysicalFitOn (sample : Set Object) tolerance → 0 < shift →
    (∀ object ∈ sample, data.distance object =
      distance * Real.cos (data.rightAscension object) * Real.cos (data.declination object)) →
    let alternative : Data Object := { data with
      solar := ⟨data.solar.x - shift * distance, data.solar.y, data.solar.z⟩
      coefficient := data.coefficient + shift }
    alternative.PhysicalFitOn (sample : Set Object) tolerance ∧
    (∀ object ∈ sample, (alternative.radialReadout object).peculiar = (data.radialReadout object).peculiar) ∧
    (∀ weight, alternative.weightedResidualLoss sample weight = data.weightedResidualLoss sample weight) ∧
    alternative.distance = data.distance ∧ alternative.coefficient ≠ data.coefficient :=
  an_exact_distance_scale_does_not_remove_a_joint_solar_coefficient_degeneracy

example :
    let data : Data (Fin 2) := { Countermodels.control with
      distance := fun object => if object = 0 then 1 else 1 / 2
      observedVelocity := fun object => if object = 0 then 700 else 350
      rightAscension := fun object => if object = 0 then 0 else Real.pi / 3 }
    let alternative : Data (Fin 2) := { data with
      solar := ⟨data.solar.x - 100, data.solar.y, data.solar.z⟩
      coefficient := data.coefficient + 100 }
    data.PhysicalFitOn Set.univ 100 ∧ alternative.PhysicalFitOn Set.univ 100 ∧
    (∀ object, (alternative.radialReadout object).peculiar = (data.radialReadout object).peculiar) ∧
    (∀ weight, alternative.weightedResidualLoss Finset.univ weight = data.weightedResidualLoss Finset.univ weight) ∧
    alternative.distance = data.distance ∧
    data.distance 0 ≠ data.distance 1 ∧ data.rightAscension 0 ≠ data.rightAscension 1 ∧
    (data.radialReadout 0).peculiar = 100 ∧ (data.radialReadout 1).peculiar = 50 ∧
    data.coefficient = 500 ∧ alternative.coefficient = 600 :=
  Countermodels.distinct_directions_and_exact_distances_can_retain_a_joint_fit_ambiguity

example : let data : Data (Fin 2) := { Countermodels.control with
      rightAscension := fun object => if object = 0 then 0 else Real.pi }
    data.PhysicalFitOn Set.univ 150 ∧
    (data.radialReadout 0).peculiar = 100 ∧ (data.radialReadout 1).peculiar = 150 ∧
    (data.observedVelocity 0 + data.observedVelocity 1) / (data.distance 0 + data.distance 1) = 1750 / 3 ∧
    |data.coefficient - (data.observedVelocity 0 + data.observedVelocity 1) /
      (data.distance 0 + data.distance 1)| = 250 / 3 ∧
    |data.coefficient - (data.observedVelocity 0 + data.observedVelocity 1) /
      (data.distance 0 + data.distance 1)| ≤ (100 + 150) / (data.distance 0 + data.distance 1) :=
  Countermodels.nonzero_residuals_saturate_the_antipodal_coefficient_error_bound

example : let data : Data (Fin 2) := { Countermodels.control with
      rightAscension := fun object => if object = 0 then 0 else Real.pi }
    let alternative : Data (Fin 2) := { data with solar := ⟨350 / 3, 0, 0⟩, coefficient := 1750 / 3 }
    data.PhysicalFitOn Set.univ 150 ∧ alternative.PhysicalFitOn Set.univ 150 ∧
    |(data.radialReadout 0).peculiar| ≤ 100 ∧ |(data.radialReadout 1).peculiar| ≤ 150 ∧
    (∀ object, (alternative.radialReadout object).peculiar = 0) ∧
    data.coefficient ≠ alternative.coefficient :=
  Countermodels.bounded_antipodal_residuals_do_not_identify_an_exact_coefficient

#print axioms Countermodels.bounded_antipodal_residuals_do_not_identify_an_exact_coefficient
#print axioms an_antipodal_pair_identifies_the_coefficient_even_when_the_solar_solution_changes
#print axioms Countermodels.distinct_directions_and_exact_distances_can_retain_a_joint_fit_ambiguity
#print axioms Countermodels.nonzero_residuals_saturate_the_antipodal_coefficient_error_bound

end
