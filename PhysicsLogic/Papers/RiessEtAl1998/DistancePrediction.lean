import PhysicsLogic.Framework.StandardCandleAccelerationInference
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
# Selected Distance Predictions

Riess et al. 1998, author TeX equations (2)-(4), lines 739-777. The fit uses
positive luminosity distances expressed in Mpc. An implication conditional
on a unit label is not evidence that the fitted inputs have that unit. The
selected model domain is also distinct from arbitrary numerical continuations.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace PhysicsLogic.Papers.RiessEtAl1998.DistancePrediction

open PhysicsLogic.Framework.StandardCandleCalibration

noncomputable section

inductive DistanceUnit where
  | parsec | megaparsec
deriving DecidableEq, Repr

def DistanceUnit.megaparsecsPerUnit : DistanceUnit -> Real
  | .parsec => 1 / 1000000
  | .megaparsec => 1

universe u v

structure Data (Model : Type u) (Observation : Type v) where
  selectedModels : Set Model
  fitData : Finset Observation
  distance : Model -> Observation -> Real
  distanceUnit : Model -> Observation -> DistanceUnit
  modulus : Model -> Observation -> Real

namespace Data

variable {Model : Type u} {Observation : Type v}

def physicalDistanceMpc (data : Data Model Observation) (model : Model) (observation : Observation) : Real :=
  data.distance model observation * (data.distanceUnit model observation).megaparsecsPerUnit

def HasSelectedInput (data : Data Model Observation) : Prop :=
  data.selectedModels.Nonempty ∧ data.fitData.Nonempty

/-- The previous guarded formula can be true without being applicable anywhere. -/
def UnitGuardedFormula (data : Data Model Observation) : Prop :=
  ∀ model observation, observation ∈ data.fitData →
    data.distanceUnit model observation = .megaparsec →
      0 < data.distance model observation →
        data.modulus model observation = distanceModulus (data.distance model observation)

def SelectedPredictions (data : Data Model Observation) : Prop :=
  ∀ model ∈ data.selectedModels, ∀ observation ∈ data.fitData,
    data.distanceUnit model observation = .megaparsec ∧
      0 < data.distance model observation ∧
        data.modulus model observation = distanceModulus (data.distance model observation)

theorem selected_predictions_fix_the_actual_unit_and_distance
    (data : Data Model Observation) (predictions : data.SelectedPredictions)
    (model : Model) (selected : model ∈ data.selectedModels)
    (observation : Observation) (member : observation ∈ data.fitData) :
    0 < data.physicalDistanceMpc model observation ∧
      data.modulus model observation = distanceModulus (data.physicalDistanceMpc model observation) := by
  obtain ⟨unit, positive, formula⟩ := predictions model selected observation member
  simpa [physicalDistanceMpc, unit, DistanceUnit.megaparsecsPerUnit] using And.intro positive formula

def residualSum (data : Data Model Observation) (model : Model)
    (observed variance : Observation -> Real) : Real :=
  ∑ observation ∈ data.fitData,
    (data.modulus model observation - observed observation) ^ 2 / variance observation

def geometricResidualSum (data : Data Model Observation) (model : Model)
    (observed variance : Observation -> Real) : Real :=
  ∑ observation ∈ data.fitData,
    (distanceModulus (data.physicalDistanceMpc model observation) - observed observation) ^ 2 /
      variance observation

theorem selected_predictions_determine_the_nonnegative_geometric_residual_sum
    (data : Data Model Observation) (predictions : data.SelectedPredictions)
    (model : Model) (selected : model ∈ data.selectedModels)
    (observed variance : Observation -> Real)
    (positiveVariances : ∀ observation ∈ data.fitData, 0 < variance observation) :
    0 ≤ data.residualSum model observed variance ∧
      data.residualSum model observed variance = data.geometricResidualSum model observed variance := by
  constructor
  · exact Finset.sum_nonneg fun observation member =>
      div_nonneg (sq_nonneg _) (positiveVariances observation member).le
  · apply Finset.sum_congr rfl
    intro observation member
    rw [(data.selected_predictions_fix_the_actual_unit_and_distance
      predictions model selected observation member).2]

end Data

namespace Countermodels

/-- An actual parsec coordinate, not an uninhabited observation type. -/
def guardedWrongUnits : Data Bool Unit where
  selectedModels := {false}
  fitData := {()}
  distance := fun _ _ => 100
  distanceUnit := fun _ _ => .parsec
  modulus := fun _ _ => 0

theorem a_guarded_formula_does_not_supply_selected_mpc_predictions :
    (guardedWrongUnits.HasSelectedInput ∧ guardedWrongUnits.UnitGuardedFormula ∧
      guardedWrongUnits.physicalDistanceMpc false () = 1 / 10000) ∧
      ¬guardedWrongUnits.SelectedPredictions := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact ⟨⟨false, rfl⟩, ⟨(), by simp [guardedWrongUnits]⟩⟩
  · intro model observation member unit
    cases unit
  · norm_num [Data.physicalDistanceMpc, guardedWrongUnits, DistanceUnit.megaparsecsPerUnit]
  · intro predictions
    have unit := (predictions false rfl () (by simp [guardedWrongUnits])).1
    cases unit

def selectedWithExcludedModel : Data Bool Unit where
  selectedModels := {false}
  fitData := {()}
  distance := fun model _ => if model then -1 else 100
  distanceUnit := fun _ _ => .megaparsec
  modulus := fun model _ => if model then 7 else 35

theorem selected_predictions_do_not_validate_excluded_model_distances :
    (selectedWithExcludedModel.HasSelectedInput ∧ selectedWithExcludedModel.SelectedPredictions) ∧
      ¬(∀ model observation, observation ∈ selectedWithExcludedModel.fitData →
        0 < selectedWithExcludedModel.distance model observation) := by
  refine ⟨⟨⟨⟨false, rfl⟩, ⟨(), by simp [selectedWithExcludedModel]⟩⟩, ?_⟩, ?_⟩
  · intro model selected observation member
    have same : model = false := selected
    subst model
    norm_num [selectedWithExcludedModel, distanceModulus, Calibration.decimal_log_of_one_hundred]
  · intro allModels
    have wrong := allModels true () (by simp [selectedWithExcludedModel])
    norm_num [selectedWithExcludedModel] at wrong

end Countermodels
end
end PhysicsLogic.Papers.RiessEtAl1998.DistancePrediction
