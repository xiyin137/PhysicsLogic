import PhysicsLogic.Papers.KaplanSavageWise1998

open PhysicsLogic.Papers.KaplanSavageWise1998

-- The shared nonvacuous-running endpoint retains both inputs. The source
-- equations alone must not be relabeled as evidence of parameter variation.
example {Channel Scale Momentum Coupling Term Order Regime Fit : Type}
    (f : NuclearScatteringFramework Channel Scale Momentum Coupling Term Order Regime Fit)
    (channel : Channel) (momentum : Momentum) :
    (f.toRenormalizedPredictionContext channel momentum).parameterFlowCalculation
        ⟨channel, momentum⟩ ↔
      f.pionInclusiveRGControlledCouplings ∧ f.SampledPionParameterVariation := Iff.rfl
