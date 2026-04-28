import PhysicsLogic.GeneralRelativity.Schwarzschild

/-!
# Schwarzschild Black-Hole Validation Example

The repo no longer packages a global `SchwarzschildTheory` whose fields assert
the vacuum Einstein equation, Killing symmetries, horizon identity, and
curvature singularity.  This example therefore stays at the current honest
frontier: the coordinate zero-locus theorem supplies a concrete point of the
Schwarzschild lapse horizon, but it is not promoted to a full `BlackHole`
instance until the connection, curvature, asymptotic structure, and event
horizon are derived.
-/

set_option autoImplicit false

namespace PhysicsLogic.Examples.SchwarzschildBlackHole

open PhysicsLogic.GeneralRelativity
open PhysicsLogic.SpaceTime

/-- Concrete subtype witness for the displayed positive-axis point on the
Schwarzschild lapse-zero horizon. -/
noncomputable def schwarzschildHorizonAxisWitness
    {consts : GRConstants} {M : MassScale} {hM : M > 0}
    : {x : SpaceTimePoint // x ∈ SchwarzschildHorizon consts M} :=
  ⟨schwarzschildAxisPointAtTwiceGravLength consts M,
    schwarzschildAxisPointAtTwiceGravLength_mem consts M hM⟩

end PhysicsLogic.Examples.SchwarzschildBlackHole
