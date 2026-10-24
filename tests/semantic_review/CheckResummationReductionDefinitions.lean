import PhysicsLogic.Framework.LargeScatteringLengthResummation

set_option autoImplicit false

open PhysicsLogic.Framework

universe uS uP uR uD uT uDer
variable {System : Type uS} {Momentum : Type uP} {Regime : Type uR}
  {Description : Type uD} {Target : Type uT}

-- The compact meaning retains the same selected objects and all five
-- physical predicates. No realization-adapter structures are needed here.
example (model : LargeScatteringLengthResummationCalculationModel
    System Momentum Regime Description Target) :
    model.DirectLargeLengthResummationDerivationalReductionAt ↔
      ((model.validAt (model.system, model.momentum) model.regime ∧
        model.largeTwoBodyScatteringLengthAt model.system model.regime) ∧
      model.allOrderTwoBodyResummationRequiredAt
        model.resummedDescription model.system model.momentum model.regime ∧
      model.resummedDescriptionObtainedAt
        model.resummedDescription model.system model.momentum model.regime ∧
      model.lowEnergyTargetRecoveredByAt model.lowEnergyTarget model.resummedDescription
        model.system model.momentum model.regime) := Iff.rfl

example (model : LargeScatteringLengthResummationCalculationModel
    System Momentum Regime Description Target)
    {Derivation : Type uDer} (selected : Derivation) (obtains : Derivation -> Prop) :
    model.DirectSourceLargeLengthResummationDerivationalReductionAt selected obtains ↔
      (obtains selected ∧
      ((model.validAt (model.system, model.momentum) model.regime ∧
        model.largeTwoBodyScatteringLengthAt model.system model.regime) ∧
      model.allOrderTwoBodyResummationRequiredAt
        model.resummedDescription model.system model.momentum model.regime ∧
      model.resummedDescriptionObtainedAt
        model.resummedDescription model.system model.momentum model.regime ∧
      model.lowEnergyTargetRecoveredByAt model.lowEnergyTarget model.resummedDescription
        model.system model.momentum model.regime)) := Iff.rfl
