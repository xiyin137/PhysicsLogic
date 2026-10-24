import PhysicsLogic.Papers.WittenIndex1982.LargeFieldDeformation

open PhysicsLogic.Papers.WittenIndex1982.LargeFieldDeformation

universe u
variable {Regime : Type u} (data : Readout Regime) (source target : Regime)

example : Parameter = Set.Icc (0 : Real) 1 := rfl
example : ParameterPath Regime = (Parameter → Regime) := rfl
example : beginning.val = 0 := rfl
example : ending.val = 1 := rfl
example (parameter : Parameter) : (reverseParameter parameter).val = 1 - parameter.val := rfl
example (path : ParameterPath Regime) (parameter : Parameter) :
    reversePath path parameter = path (reverseParameter parameter) := rfl

example (configuration : Type) (fieldSize : configuration → Real)
    (energy : Regime → configuration → Real) (path : Regime → Regime → Real → Regime) :
    Readout Regime := ⟨configuration, fieldSize, energy, path⟩

example (parameter : Parameter) : data.selectedPath source target parameter =
    data.path source target parameter.val := rfl

example : data.SharedLargeFieldDomain =
    ((∀ configuration, 0 ≤ data.fieldSize configuration) ∧
      ∀ radius : Real, ∃ configuration, radius < data.fieldSize configuration) := rfl
example : data.SourcePathAt source target =
    (data.path source target 0 = source ∧ data.path source target 1 = target ∧
      ∀ configuration, ContinuousOn
        (fun parameter => data.energy (data.path source target parameter) configuration)
        (Set.Icc (0 : Real) 1)) := rfl
example : data.HasSourceLargeFieldOrderBound source target =
    (∃ coefficient offset radius : Real,
      0 ≤ coefficient ∧ 0 ≤ offset ∧ 0 ≤ radius ∧
        ∀ parameter ∈ Set.Icc (0 : Real) 1, ∀ configuration,
          radius ≤ data.fieldSize configuration →
            |data.energy (data.path source target parameter) configuration -
              data.energy source configuration| ≤
                coefficient * |data.energy source configuration| + offset) := rfl
example : data.ControlledPathAt source target =
    (data.SharedLargeFieldDomain ∧ data.SourcePathAt source target ∧
      data.HasSourceLargeFieldOrderBound source target) := rfl
