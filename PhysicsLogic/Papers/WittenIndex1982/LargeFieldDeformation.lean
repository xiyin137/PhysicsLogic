import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith

/-!
# The large-field input to the protected-index argument

Witten pp. 259-260 requires changes within the original Hilbert-space
realization and controls the terms present at large field strengths.
This interface exposes a selected parameter path and its large-field energy
readout. It is not a quantum spectral-continuity or no-incoming-state theorem.
The bound is directional relative to the source energy; it does not assert
equal leading coefficients, uniform confinement, or an unchanged kernel.
-/

set_option autoImplicit false

namespace PhysicsLogic.Papers.WittenIndex1982.LargeFieldDeformation

universe u

abbrev Parameter := Set.Icc (0 : Real) 1
abbrev ParameterPath (Regime : Type u) := Parameter → Regime

def beginning : Parameter := ⟨0, le_refl 0, zero_le_one⟩
def ending : Parameter := ⟨1, zero_le_one, le_refl 1⟩

def reverseParameter (parameter : Parameter) : Parameter :=
  ⟨1 - parameter.val, by constructor <;> linarith [parameter.property.1, parameter.property.2]⟩

def reversePath {Regime : Type u} (path : ParameterPath Regime) : ParameterPath Regime :=
  fun parameter => path (reverseParameter parameter)

theorem reversing_a_parameter_twice_is_the_same_parameter (parameter : Parameter) :
    reverseParameter (reverseParameter parameter) = parameter := by
  apply Subtype.ext
  change 1 - (1 - parameter.val) = parameter.val
  ring

theorem reversing_a_path_twice_is_the_same_path {Regime : Type u} (path : ParameterPath Regime) :
    reversePath (reversePath path) = path := by
  funext parameter
  simp only [reversePath, reversing_a_parameter_twice_is_the_same_parameter]

structure Readout (Regime : Type u) where
  Configuration : Type
  fieldSize : Configuration → Real
  energy : Regime → Configuration → Real
  path : Regime → Regime → Real → Regime

namespace Readout

variable {Regime : Type u}

def selectedPath (data : Readout Regime) (source target : Regime) : ParameterPath Regime :=
  fun parameter => data.path source target parameter.val

def SharedLargeFieldDomain (data : Readout Regime) : Prop :=
  (∀ configuration, 0 ≤ data.fieldSize configuration) ∧
    ∀ radius : Real, ∃ configuration, radius < data.fieldSize configuration

def SourcePathAt (data : Readout Regime) (source target : Regime) : Prop :=
  data.path source target 0 = source ∧ data.path source target 1 = target ∧
    ∀ configuration, ContinuousOn
      (fun parameter => data.energy (data.path source target parameter) configuration)
      (Set.Icc (0 : Real) 1)

theorem the_selected_and_reversed_paths_have_the_same_source_endpoints
    (data : Readout Regime) (source target : Regime) (pathAt : data.SourcePathAt source target) :
    data.selectedPath source target beginning = source ∧
      data.selectedPath source target ending = target ∧
        reversePath (data.selectedPath source target) beginning = target ∧
          reversePath (data.selectedPath source target) ending = source := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [selectedPath, beginning] using pathAt.1
  · simpa only [selectedPath, ending] using pathAt.2.1
  · simpa [reversePath, selectedPath, reverseParameter, beginning] using pathAt.2.1
  · simpa [reversePath, selectedPath, reverseParameter, ending] using pathAt.1

/-- One finite bound for the entire selected path, not a different bound
for every field or a pointwise-continuity claim. The coefficient is
dimensionless, the offset has energy units, and the radius has field-size
units. No numerical tolerance or unit energy is assigned by definition. -/
def HasSourceLargeFieldOrderBound (data : Readout Regime) (source target : Regime) : Prop :=
  ∃ coefficient offset radius : Real,
    0 ≤ coefficient ∧ 0 ≤ offset ∧ 0 ≤ radius ∧
      ∀ parameter ∈ Set.Icc (0 : Real) 1, ∀ configuration,
        radius ≤ data.fieldSize configuration →
          |data.energy (data.path source target parameter) configuration -
            data.energy source configuration| ≤
              coefficient * |data.energy source configuration| + offset

def ControlledPathAt (data : Readout Regime) (source target : Regime) : Prop :=
  data.SharedLargeFieldDomain ∧ data.SourcePathAt source target ∧
    data.HasSourceLargeFieldOrderBound source target

theorem controlled_path_iff_explicit_parameter_path_and_large_field_bound
    (data : Readout Regime) (source target : Regime) :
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
                  coefficient * |data.energy source configuration| + offset) := by
  rfl

/-- Positivity of these existential witnesses is a presentation choice,
not three additional physical assumptions on the energy family. -/
theorem source_order_bound_iff_strictly_positive_witnesses
    (data : Readout Regime) (source target : Regime) :
    data.HasSourceLargeFieldOrderBound source target ↔
      ∃ coefficient offset radius : Real,
        0 < coefficient ∧ 0 < offset ∧ 0 < radius ∧
          ∀ parameter ∈ Set.Icc (0 : Real) 1, ∀ configuration,
            radius ≤ data.fieldSize configuration →
              |data.energy (data.path source target parameter) configuration -
                data.energy source configuration| ≤
                  coefficient * |data.energy source configuration| + offset := by
  constructor
  · rintro ⟨coefficient, offset, radius, coefficientNonnegative, offsetNonnegative,
      radiusNonnegative, bounded⟩
    refine ⟨coefficient + 1, offset + 1, radius + 1, by linarith, by linarith, by linarith, ?_⟩
    intro parameter selected configuration beyond
    have previous := bounded parameter selected configuration (by linarith)
    nlinarith [abs_nonneg (data.energy source configuration)]
  · rintro ⟨coefficient, offset, radius, coefficientPositive, offsetPositive, radiusPositive, bounded⟩
    exact ⟨coefficient, offset, radius, coefficientPositive.le, offsetPositive.le, radiusPositive.le, bounded⟩

end Readout
end PhysicsLogic.Papers.WittenIndex1982.LargeFieldDeformation
