import PhysicsLogicConsumer.LocalInvariance

set_option autoImplicit false
noncomputable section
open PhysicsLogic.Paradigm.EquivalencePrinciples
open PhysicsLogicConsumer.LocalInvariance

example (a b : Real) : response a b = LocalNongravitationalExperimentContext.mk
    (fun _ => True) (fun _ p => 0 <= p /\ p <= 1)
    (fun f p => (0 <= f /\ f <= 1) /\ (0 <= p /\ p <= 1))
    (fun f g p => (0 <= f /\ f <= 1) /\ (0 <= g /\ g <= 1) /\ (0 <= p /\ p <= 1))
    (fun _ f p => 1 + a * f ^ 2 + b * p) := rfl

example : disconnected = LocalNongravitationalExperimentContext.mk
    (fun _ => True) (fun _ _ => True)
    (fun f p => f.1 = decide (p = 2))
    (fun f g _ => f.1 = g.1)
    (fun _ _ p => if p = 2 then 2 else 1) := rfl

example : unmatched = LocalNongravitationalExperimentContext.mk
    (fun _ => True) (fun _ _ => True)
    (fun f p => f = p) (fun f g _ => f = g)
    (fun _ _ p => if p then 2 else 1) := rfl
