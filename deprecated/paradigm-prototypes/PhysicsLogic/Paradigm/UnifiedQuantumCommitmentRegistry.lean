import PhysicsLogic.Philosophy.DescriptiveCompleteness
import PhysicsLogic.Philosophy.Representation

/-!
# Deprecated Unified Quantum Commitment Registry

This historical structure stored supplemented completion, linear relative
states, stochastic localization, and relational assignment in one context.
It forced every paper adapter to manufacture relations belonging only to the
other interpretations. The active module now exposes four exact contexts.
-/

set_option autoImplicit false

namespace PhysicsLogic.Deprecated.UnifiedQuantumCommitmentRegistry

open PhysicsLogic.Philosophy.DescriptiveCompleteness
open PhysicsLogic.Philosophy.Representation

universe uDescription uState uSupplement uDynamics uSystem uBranch uRecord
  uObservable uValue uRegime

structure QuantumCommitmentContext
    (Description : Type uDescription) (State : Type uState)
    (Supplement : Type uSupplement) (Dynamics : Type uDynamics)
    (System : Type uSystem) (Branch : Type uBranch)
    (Record : Type uRecord) (Observable : Type uObservable)
    (Value : Type uValue) (Regime : Type uRegime) where
  completeness : CompletenessContext Description State Regime
  predictions : PredictionContext Description Regime Observable Value
  extendsWith : Description → Supplement → Description → Prop
  physicalSystem : System → Prop
  observerSystem : System → Prop
  consciousSystem : System → Prop
  governs : Dynamics → System → Regime → Prop
  deterministicEvolution : Dynamics → Regime → Prop
  linearEvolution : Dynamics → Regime → Prop
  stochasticEvolution : Dynamics → Regime → Prop
  fundamentalCollapse : Dynamics → Regime → Prop
  spontaneouslyLocalizes : Dynamics → Regime → Prop
  branchComponent : Branch → Description → Regime → Prop
  branchRetained : Branch → Description → Regime → Prop
  systemInBranch : System → Branch → Description → Regime → Prop
  recordInBranch : Record → Branch → Description → Regime → Prop
  recordDefiniteFor : Record → System → Regime → Prop
  macroscopicRecord : Record → Prop
  recordMadeDefiniteBy : Dynamics → Record → Regime → Prop
  stateAssignedRelativeTo :
    Description → State → System → System → Regime → Prop
  stateAssignedAbsolutely :
    Description → State → System → Regime → Prop

end PhysicsLogic.Deprecated.UnifiedQuantumCommitmentRegistry
