import PhysicsLogic.Papers.WittenIndex1982.LargeFieldDeformation

open PhysicsLogic.Papers.WittenIndex1982.LargeFieldDeformation

universe u
example : ∀ parameter : Parameter, reverseParameter (reverseParameter parameter) = parameter :=
  PhysicsLogic.Papers.WittenIndex1982.LargeFieldDeformation.reversing_a_parameter_twice_is_the_same_parameter

example : ∀ {Regime : Type u} (path : ParameterPath Regime), reversePath (reversePath path) = path :=
  PhysicsLogic.Papers.WittenIndex1982.LargeFieldDeformation.reversing_a_path_twice_is_the_same_path

example : ∀ {Regime : Type u} (data : Readout Regime) (source target : Regime),
    data.SourcePathAt source target →
      data.selectedPath source target beginning = source ∧
        data.selectedPath source target ending = target ∧
          reversePath (data.selectedPath source target) beginning = target ∧
            reversePath (data.selectedPath source target) ending = source :=
  PhysicsLogic.Papers.WittenIndex1982.LargeFieldDeformation.Readout.the_selected_and_reversed_paths_have_the_same_source_endpoints

example : ∀ {Regime : Type u} (data : Readout Regime) (source target : Regime),
    data.ControlledPathAt source target ↔
      ((∀ configuration, 0 ≤ data.fieldSize configuration) ∧
        ∀ radius : Real, ∃ configuration, radius < data.fieldSize configuration) ∧
      (data.path source target 0 = source ∧ data.path source target 1 = target ∧
        ∀ configuration, ContinuousOn
          (fun parameter => data.energy (data.path source target parameter) configuration)
          (Set.Icc (0 : Real) 1)) ∧
      (∃ coefficient offset radius : Real,
        0 ≤ coefficient ∧ 0 ≤ offset ∧ 0 ≤ radius ∧
          ∀ parameter ∈ Set.Icc (0 : Real) 1, ∀ configuration,
            radius ≤ data.fieldSize configuration →
              |data.energy (data.path source target parameter) configuration -
                data.energy source configuration| ≤
                  coefficient * |data.energy source configuration| + offset) :=
  PhysicsLogic.Papers.WittenIndex1982.LargeFieldDeformation.Readout.controlled_path_iff_explicit_parameter_path_and_large_field_bound

example : ∀ {Regime : Type u} (data : Readout Regime) (source target : Regime),
    data.HasSourceLargeFieldOrderBound source target ↔
      ∃ coefficient offset radius : Real,
        0 < coefficient ∧ 0 < offset ∧ 0 < radius ∧
          ∀ parameter ∈ Set.Icc (0 : Real) 1, ∀ configuration,
            radius ≤ data.fieldSize configuration →
              |data.energy (data.path source target parameter) configuration -
                data.energy source configuration| ≤
                  coefficient * |data.energy source configuration| + offset :=
  PhysicsLogic.Papers.WittenIndex1982.LargeFieldDeformation.Readout.source_order_bound_iff_strictly_positive_witnesses

#print axioms PhysicsLogic.Papers.WittenIndex1982.LargeFieldDeformation.Readout.controlled_path_iff_explicit_parameter_path_and_large_field_bound
#print axioms PhysicsLogic.Papers.WittenIndex1982.LargeFieldDeformation.Readout.source_order_bound_iff_strictly_positive_witnesses
#print axioms PhysicsLogic.Papers.WittenIndex1982.LargeFieldDeformation.reversing_a_parameter_twice_is_the_same_parameter
#print axioms PhysicsLogic.Papers.WittenIndex1982.LargeFieldDeformation.reversing_a_path_twice_is_the_same_path
#print axioms PhysicsLogic.Papers.WittenIndex1982.LargeFieldDeformation.Readout.the_selected_and_reversed_paths_have_the_same_source_endpoints
