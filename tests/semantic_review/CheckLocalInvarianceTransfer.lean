import PhysicsLogic.Paradigm.EquivalencePrinciples

set_option autoImplicit false
open PhysicsLogic.Paradigm.EquivalencePrinciples
variable {E F P R : Type}

example : forall (context : LocalNongravitationalExperimentContext E F P R),
    context.LocalLorentzInvariance -> context.LocalPositionInvariance ->
    forall (experiment : E) (p q : P) (f g : F),
    context.nongravitationalExperiment experiment -> context.localAt experiment p ->
    context.localAt experiment q -> context.freelyFallingFrameAt f p ->
    context.freelyFallingFrameAt g p -> context.freelyFallingFrameAt g q ->
    context.relativelyUniformAt f g p ->
    context.experimentResult experiment f p = context.experimentResult experiment g q :=
  local_lorentz_and_position_invariance_transfer_between_available_frames

#print axioms local_lorentz_and_position_invariance_transfer_between_available_frames
