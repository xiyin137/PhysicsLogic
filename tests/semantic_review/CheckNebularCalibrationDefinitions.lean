import PhysicsLogicConsumer.NebularCalibration

set_option autoImplicit false
noncomputable section
open PhysicsLogic.Framework
open PhysicsLogicConsumer.NebularCalibration
open scoped BigOperators
universe u
variable {Object : Type u}

example (d v s : Object -> Real) (k : Real) :
    (NebularRadialData.mk d v s k).distance = d ∧ (NebularRadialData.mk d v s k).observedVelocity = v ∧
      (NebularRadialData.mk d v s k).solarReflex = s ∧ (NebularRadialData.mk d v s k).coefficient = k :=
  ⟨rfl, rfl, rfl, rfl⟩

example (data : NebularRadialData Object) (object : Object) :
    data.correctedVelocity object = data.observedVelocity object - data.solarReflex object := rfl
example (data : NebularRadialData Object) (object : Object) :
    data.residual object = data.correctedVelocity object - data.coefficient * data.distance object := rfl
example (data : NebularRadialData Object) (sample : Finset Object) (weight : Object -> Real) :
    data.fixedWeightLoss sample weight = ∑ object ∈ sample, weight object * data.residual object ^ 2 := rfl
example (data : NebularRadialData Object) (sample : Finset Object) :
    data.PositiveFiniteDistances sample ↔ sample.Nonempty ∧ ∀ object ∈ sample, 0 < data.distance object := Iff.rfl
example (data : NebularRadialData Object) (scale : Real) :
    data.rescaleDistance scale = NebularRadialData.mk (fun object => scale * data.distance object)
      data.observedVelocity data.solarReflex (data.coefficient / scale) := rfl
example (data : NebularRadialData Object) (offset : Object -> Real) :
    data.shiftReference offset = NebularRadialData.mk data.distance
      (fun object => data.observedVelocity object - offset object)
      (fun object => data.solarReflex object - offset object) data.coefficient := rfl
example (data : NebularRadialData Object) (sample : Finset Object) (scale : Real) :
    data.NonvacuousScaleComparisonAt sample scale ↔
      data.PositiveFiniteDistances sample ∧ 0 < scale ∧
      (data.rescaleDistance scale).PositiveFiniteDistances sample ∧
      ∀ object ∈ sample,
        (data.rescaleDistance scale).correctedVelocity object = data.correctedVelocity object ∧
        (data.rescaleDistance scale).residual object = data.residual object := Iff.rfl

example : data = NebularRadialData.mk
    (fun object => if object = 0 then 1 else if object = 1 then 3 else 4)
    (fun object => if object = 0 then 11 else if object = 1 then 17 else 32)
    (fun object => if object = 0 then 2 else if object = 1 then -3 else 1) 7 := rfl
example (object : Fin 3) : weight object = if object = 0 then 1 else if object = 1 then 2 else 4 := rfl
