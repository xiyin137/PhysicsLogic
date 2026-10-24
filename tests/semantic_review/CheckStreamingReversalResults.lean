import PhysicsLogic.Framework.CollisionlessKineticPoisson

open PhysicsLogic.Framework.ElectrostaticKinetic

example : ∀ (k : Real) (initial : Real -> Complex) (turn elapsed v : Real),
    freeStreamingAmplitude k (fun w => freeStreamingAmplitude k initial turn (-w)) elapsed v =
      freeStreamingAmplitude k initial (turn - elapsed) (-v) :=
  velocity_reversal_conjugates_free_streaming
example : ∀ (k : Real) (initial : Real -> Complex) (turn v : Real),
    freeStreamingAmplitude k (fun w => freeStreamingAmplitude k initial turn (-w)) turn v =
      initial (-v) := velocity_reversal_and_forward_streaming_recover_reflected_initial

#print axioms velocity_reversal_and_forward_streaming_recover_reflected_initial
