import PhysicsLogic.Framework.LargeScatteringLengthResummation

set_option autoImplicit false

open PhysicsLogic.Framework

universe uS uP uR uD uT uDer
variable {System : Type uS} {Momentum : Type uP} {Regime : Type uR}
  {Description : Type uD} {Target : Type uT}

-- Independently retain the full former contracts, including their universal
-- bridge and the selected realization, support, and recovered behavior.
example : forall (model : LargeScatteringLengthResummationCalculationModel
    System Momentum Regime Description Target),
    model.DirectLargeLengthResummationDerivationalReductionAt ↔
      (model.toDerivationalReductionContext.DerivationBridge ∧
      model.toDerivationalReductionContext.realizes
        model.selectedLargeLengthResummationSourceDescription
        model.selectedLargeLengthLowEnergyDescription ∧
      model.toDerivationalReductionContext.microSupports
        model.selectedLargeLengthResummationSourceDescription model.selectedResummedLowEnergyBehavior ∧
      model.toDerivationalReductionContext.macroExhibits
        model.selectedLargeLengthLowEnergyDescription model.selectedResummedLowEnergyBehavior) :=
  PhysicsLogic.Framework.LargeScatteringLengthResummationCalculationModel.direct_reduction_iff_full_realization

example : forall (model : LargeScatteringLengthResummationCalculationModel
    System Momentum Regime Description Target)
    {Derivation : Type uDer} (selected : Derivation) (obtains : Derivation -> Prop),
    model.DirectSourceLargeLengthResummationDerivationalReductionAt selected obtains ↔
      (let context := model.toSourceSensitiveDerivationalReductionContext selected obtains
      context.DerivationBridge ∧
      context.realizes (model.selectedLargeLengthResummationDerivationSourceDescription selected)
        model.selectedLargeLengthLowEnergyDescription ∧
      context.microSupports (model.selectedLargeLengthResummationDerivationSourceDescription selected)
        model.selectedResummedLowEnergyBehavior ∧
      context.macroExhibits model.selectedLargeLengthLowEnergyDescription
        model.selectedResummedLowEnergyBehavior) :=
  PhysicsLogic.Framework.LargeScatteringLengthResummationCalculationModel.source_reduction_iff_full_realization

#print axioms PhysicsLogic.Framework.LargeScatteringLengthResummationCalculationModel.direct_reduction_iff_full_realization
#print axioms PhysicsLogic.Framework.LargeScatteringLengthResummationCalculationModel.source_reduction_iff_full_realization
