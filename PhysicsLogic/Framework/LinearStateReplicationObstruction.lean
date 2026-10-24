import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum

/-!
# Linear State-Replication Obstruction

Wootters-Zurek 1982 and Dieks 1982 independently use the same narrow
inference. A proposed device copies two selected quantum states. Linearity
then fixes the device output on a nontrivial superposition of those states.
For deterministic evolution, that linear output cannot coexist with the
different output required to copy the superposed state. The same device
therefore cannot copy every state in the selected system.

The neutral shared inference does not define Hilbert spaces, tensor products,
polarization, spin, EPR correlations, signalling, density matrices,
stimulated emission, or measurement statistics. Separate source-valued
countermodels retain the original physical distinctions without promoting
them to premises of the paper-independent obstruction.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uSystem uState uDevice uMachineState uOutput uRegime
  uTheory uWorld uDerivation

/-- The selected linearity, deterministic-output, and mismatch constraint. -/
structure LinearReplicationConstraint
    (Description : Type uDescription) (System : Type uSystem)
    (State : Type uState) (Device : Type uDevice)
    (MachineState : Type uMachineState) (Output : Type uOutput)
    (Regime : Type uRegime) where
  description : Description
  system : System
  firstBasisState : State
  secondBasisState : State
  superposedState : State
  device : Device
  readyMachineState : MachineState
  linearOutput : Output
  requiredCloneOutput : Output
  regime : Regime

/-- Exclusion of arbitrary replication by one selected device and system. -/
structure ArbitraryStateReplicationExclusionPhenomenon
    (System : Type uSystem) (State : Type uState)
    (Device : Type uDevice) (Output : Type uOutput)
    (Regime : Type uRegime) where
  system : System
  superposedState : State
  device : Device
  requiredCloneOutput : Output
  regime : Regime

/--
Proof-free data retained by the repeated linear-replication inference.
`cloneOutput` selects the complete device-plus-copy output required for each
input state; it does not assert that the device can produce that output.
-/
structure LinearStateReplicationModel
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Device : Type uDevice)
    (MachineState : Type uMachineState)
    (Output : Type uOutput)
    (Regime : Type uRegime) where
  description : Description
  system : System
  firstBasisState : State
  secondBasisState : State
  superposedState : State
  device : Device
  readyMachineState : MachineState
  linearOutput : Output
  regime : Regime
  cloneOutput : State → Output
  validAt : Description → Regime → Prop
  stateOfAt : State → System → Regime → Prop
  statesDistinctAt : State → State → Regime → Prop
  nontrivialSuperpositionAt : State → State → State → Regime → Prop
  deviceReadyAt : Device → MachineState → Regime → Prop
  linearEvolutionAt : Device → Regime → Prop
  evolvesToAt :
    Device → State → MachineState → Output → Regime → Prop
  copiesStateAt : Output → State → Regime → Prop

/--
Proof-free source constraint for one paper-local replication-obstruction
derivation. It contains no proof that the derivation obtains and no exclusion
output.
-/
structure LinearReplicationSourceConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Device : Type uDevice)
    (MachineState : Type uMachineState)
    (Output : Type uOutput)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  model :
    LinearStateReplicationModel
      Description System State Device MachineState Output Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/-- The theory using the selected replication calculation remains distinct. -/
structure LinearStateReplicationTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Device : Type uDevice)
    (MachineState : Type uMachineState)
    (Output : Type uOutput)
    (Regime : Type uRegime) where
  theory : Theory
  model : LinearStateReplicationModel
    Description System State Device MachineState Output Regime

/-- The represented physical system remains distinct from model and theory. -/
structure LinearStateReplicationWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Device : Type uDevice)
    (MachineState : Type uMachineState)
    (Output : Type uOutput)
    (Regime : Type uRegime) where
  world : World
  model : LinearStateReplicationModel
    Description System State Device MachineState Output Regime

/-- Exact shared claims exposed by the neutral inference. -/
inductive LinearStateReplicationClaim where
  | selectedLinearReplicationSemantics
  | selectedReplicationSetup
  | pairwiseDistinctSelectedStates
  | twoBasisStatesReplicated
  | selectedEvolutionOutputUnique
  | superpositionLinearityCalculation
  | superpositionLinearOutput
  | superpositionOutputMismatchCalculation
  | superpositionOutputMismatch
  | routeApplicable
  | arbitraryStateReplicationExcluded
  | establishedLinearReplicationObstruction
deriving DecidableEq, Repr

/-- Paper-local theory and world interpretation of the neutral inference. -/
structure LinearStateReplicationInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Device : Type uDevice)
    (MachineState : Type uMachineState)
    (Output : Type uOutput)
    (Regime : Type uRegime) where
  theoryUsesLinearReplicationModel :
    Theory →
      LinearStateReplicationModel
        Description System State Device MachineState Output Regime → Prop
  linearReplicationModelRepresentsWorld :
    LinearStateReplicationModel
        Description System State Device MachineState Output Regime →
      World → Prop
  theoryClaim :
    Theory →
      LinearStateReplicationModel
        Description System State Device MachineState Output Regime →
      LinearStateReplicationClaim → Prop
  physicalClaim :
    World →
      LinearStateReplicationModel
        Description System State Device MachineState Output Regime →
      LinearStateReplicationClaim → Prop

/--
Neutral vocabulary for the repeated inference. Each relation receives its
physical meaning only through a paper-local adapter.
-/
structure LinearStateReplicationContext
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Device : Type uDevice)
    (MachineState : Type uMachineState)
    (Output : Type uOutput)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedSystem : System
  selectedFirstBasisState : State
  selectedSecondBasisState : State
  selectedSuperposedState : State
  selectedDevice : Device
  selectedReadyMachineState : MachineState
  selectedLinearOutput : Output
  selectedRegime : Regime
  validity : ValidityContext Description Regime
  cloneOutput : State → Output
  stateOfAt : State → System → Regime → Prop
  statesDistinctAt : State → State → Regime → Prop
  nontrivialSuperpositionAt : State → State → State → Regime → Prop
  deviceReadyAt : Device → MachineState → Regime → Prop
  linearEvolutionAt : Device → Regime → Prop
  evolvesToAt :
    Device → State → MachineState → Output → Regime → Prop
  copiesStateAt : Output → State → Regime → Prop

namespace LinearStateReplicationModel

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {State : Type uState}
  {Device : Type uDevice}
  {MachineState : Type uMachineState}
  {Output : Type uOutput}
  {Regime : Type uRegime}

/-- The selected device produces the selected exact-copy output for a state. -/
def ReplicatesSelectedStateAt
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime)
    (state : State) : Prop :=
  model.stateOfAt state model.system model.regime ∧
    model.evolvesToAt model.device state model.readyMachineState
        (model.cloneOutput state) model.regime ∧
      model.copiesStateAt (model.cloneOutput state) state model.regime

/--
The two copied basis states and the selected nontrivial superposition are
three different state objects. Paper-local distinction and superposition
predicates remain separately retained because they carry additional physical
meaning beyond Lean equality.
-/
def PairwiseDistinctSelectedStates
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime) : Prop :=
  model.firstBasisState ≠ model.secondBasisState ∧
    model.superposedState ≠ model.firstBasisState ∧
      model.superposedState ≠ model.secondBasisState

/--
The common setup includes two copied states, a nontrivial superposition, and
a device governed by linear evolution. It does not assert the desired result
for the superposed state.
-/
def SelectedReplicationSetup
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime) : Prop :=
  model.validAt model.description model.regime ∧
    model.PairwiseDistinctSelectedStates ∧
      model.statesDistinctAt
          model.firstBasisState model.secondBasisState model.regime ∧
        model.nontrivialSuperpositionAt
            model.superposedState model.firstBasisState model.secondBasisState
              model.regime ∧
          model.stateOfAt model.superposedState model.system model.regime ∧
            model.deviceReadyAt
                model.device model.readyMachineState model.regime ∧
              model.linearEvolutionAt model.device model.regime ∧
                model.ReplicatesSelectedStateAt model.firstBasisState ∧
                  model.ReplicatesSelectedStateAt model.secondBasisState

/-- The selected deterministic evolution has a unique output. -/
def SelectedEvolutionOutputUnique
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime) : Prop :=
  ∀ output₁ output₂,
    model.evolvesToAt model.device model.superposedState
        model.readyMachineState output₁ model.regime →
      model.evolvesToAt model.device model.superposedState
          model.readyMachineState output₂ model.regime →
        output₁ = output₂

/--
Exact output of the paper-local linearity and output-comparison calculation.
The calculation is implication-valued so its physical setup remains an
explicit premise.
-/
def SuperpositionLinearityCalculation
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime) : Prop :=
  model.SelectedReplicationSetup →
    model.evolvesToAt model.device model.superposedState
      model.readyMachineState model.linearOutput model.regime

/--
Paper-local comparison showing that the linear output is not the complete
output required to copy the selected superposition.
-/
def SuperpositionOutputMismatchCalculation
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime) : Prop :=
  model.SelectedReplicationSetup →
    model.linearOutput ≠ model.cloneOutput model.superposedState

/-- The same device produces an exact-copy output for every selected state. -/
def ArbitraryStateReplicator
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime) : Prop :=
  ∀ state,
    model.stateOfAt state model.system model.regime →
      model.evolvesToAt model.device state model.readyMachineState
          (model.cloneOutput state) model.regime ∧
        model.copiesStateAt (model.cloneOutput state) state model.regime

def TechnicalRouteApplicable
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime) : Prop :=
  model.SelectedReplicationSetup ∧
    model.SelectedEvolutionOutputUnique ∧
      model.SuperpositionLinearityCalculation ∧
        model.SuperpositionOutputMismatchCalculation

/--
The direct physical content of the no-replication result on one inhabited
model. It retains the deterministic two-state setup, the actual linear output,
the actual mismatch with the required clone output, and the resulting
obstruction. The implication-valued calculation route is reconstructible but
is not stored in the result.
-/
def NonvacuousLinearStateReplicationObstructionAt
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime) : Prop :=
  model.SelectedReplicationSetup ∧
    model.SelectedEvolutionOutputUnique ∧
      model.evolvesToAt model.device model.superposedState
          model.readyMachineState model.linearOutput model.regime ∧
        model.linearOutput ≠ model.cloneOutput model.superposedState ∧
          ¬model.ArbitraryStateReplicator

def selectedLinearReplicationConstraint
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime) :
    LinearReplicationConstraint
      Description System State Device MachineState Output Regime where
  description := model.description
  system := model.system
  firstBasisState := model.firstBasisState
  secondBasisState := model.secondBasisState
  superposedState := model.superposedState
  device := model.device
  readyMachineState := model.readyMachineState
  linearOutput := model.linearOutput
  requiredCloneOutput := model.cloneOutput model.superposedState
  regime := model.regime

/-- The exact model and typed paper derivation selected as source constraint. -/
def selectedLinearReplicationSourceConstraint
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    LinearReplicationSourceConstraint
      Description System State Device MachineState Output Regime Derivation where
  model := model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedArbitraryStateReplicationExclusionPhenomenon
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime) :
    ArbitraryStateReplicationExclusionPhenomenon
      System State Device Output Regime where
  system := model.system
  superposedState := model.superposedState
  device := model.device
  requiredCloneOutput := model.cloneOutput model.superposedState
  regime := model.regime

/-!
The structural projection retains the repeated no-replication inference and
nothing more. A constraint is satisfied only by the exact selected physical
model with its inhabited two-state setup, deterministic output uniqueness,
actual linear superposition output, and mismatch with the required clone
output. The explained phenomenon is exclusion of arbitrary replication by
that device. Polarization, spin, EPR, signalling, measurement, and cloning
technology remain paper-local.
-/
def toStructuralExplanationContext
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime) :
    StructuralExplanationContext
      (LinearStateReplicationModel
        Description System State Device MachineState Output Regime)
      (LinearReplicationConstraint
        Description System State Device MachineState Output Regime)
      (ArbitraryStateReplicationExclusionPhenomenon
        System State Device Output Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedLinearReplicationConstraint ∧
        regime = model.regime ∧
          constraint.description = candidate.description ∧
            constraint.system = candidate.system ∧
              constraint.firstBasisState = candidate.firstBasisState ∧
                constraint.secondBasisState = candidate.secondBasisState ∧
                  constraint.superposedState = candidate.superposedState ∧
                    constraint.device = candidate.device ∧
                      constraint.readyMachineState =
                          candidate.readyMachineState ∧
                        constraint.linearOutput = candidate.linearOutput ∧
                          constraint.requiredCloneOutput =
                              candidate.cloneOutput
                                candidate.superposedState ∧
                            constraint.regime = regime ∧
                              candidate.SelectedReplicationSetup ∧
                                candidate.SelectedEvolutionOutputUnique ∧
                                  candidate.evolvesToAt
                                      candidate.device
                                        candidate.superposedState
                                          candidate.readyMachineState
                                            candidate.linearOutput regime ∧
                                    candidate.linearOutput ≠
                                      candidate.cloneOutput
                                        candidate.superposedState
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon =
        model.selectedArbitraryStateReplicationExclusionPhenomenon ∧
        regime = model.regime ∧
          phenomenon.system = candidate.system ∧
            phenomenon.superposedState = candidate.superposedState ∧
              phenomenon.device = candidate.device ∧
                phenomenon.requiredCloneOutput =
                    candidate.cloneOutput candidate.superposedState ∧
                  phenomenon.regime = regime ∧
                    ¬candidate.ArbitraryStateReplicator

/--
Source-sensitive structural semantics. Satisfaction adds an independently
realized paper derivation to the same substantive linearity-and-mismatch
constraint used by the route-only explanation.
-/
def toSourceStructuralExplanationContext
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (LinearStateReplicationModel
        Description System State Device MachineState Output Regime)
      (LinearReplicationSourceConstraint
        Description System State Device MachineState Output Regime Derivation)
      (ArbitraryStateReplicationExclusionPhenomenon
        System State Device Output Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedLinearReplicationSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            model.toStructuralExplanationContext.satisfies candidate
              model.selectedLinearReplicationConstraint regime
  phenomenonObtains :=
    model.toStructuralExplanationContext.phenomenonObtains

/-- The linearity-and-mismatch constraint structurally explains exclusion. -/
def DirectStructuralLinearReplicationObstructionExplanationAt
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime) : Prop :=
  model.toStructuralExplanationContext.StructurallyExplains model
    model.selectedArbitraryStateReplicationExclusionPhenomenon model.regime

/-- Source-sensitive explanation of the selected no-replication phenomenon. -/
def DirectSourceStructuralLinearReplicationObstructionExplanationAt
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (model.toSourceStructuralExplanationContext
      sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedArbitraryStateReplicationExclusionPhenomenon model.regime

/--
The selected linearity-and-mismatch constraint substantively necessitates the
replication exclusion. This is the shared contradiction used by both the
route-only and source-sensitive explanations.
-/
theorem selected_linear_replication_constraint_necessitates_exclusion
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime) :
    model.toStructuralExplanationContext.ConstraintNecessitates
      model.selectedLinearReplicationConstraint
      model.selectedArbitraryStateReplicationExclusionPhenomenon
      model.regime := by
  intro candidate satisfied
  rcases satisfied with
    ⟨candidateEq, _constraintEq, _regimeEq, _descriptionEq, _systemEq,
      _firstEq, _secondEq, _superposedEq, _deviceEq, _machineEq,
      _linearOutputEq, _requiredOutputEq, _constraintRegimeEq,
      candidateSetup, candidateUnique, candidateLinearOutput,
      candidateMismatch⟩
  subst candidate
  have exclusion : ¬model.ArbitraryStateReplicator := by
    intro arbitraryReplication
    have requiredEvolution :=
      arbitraryReplication model.superposedState
        candidateSetup.2.2.2.2.1
    have equalOutputs :=
      candidateUnique model.linearOutput
        (model.cloneOutput model.superposedState)
          candidateLinearOutput requiredEvolution.1
    exact candidateMismatch equalOutputs
  exact
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, exclusion⟩

theorem
    nonvacuous_linear_replication_obstruction_realizes_structural_explanation
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime)
    (result : model.NonvacuousLinearStateReplicationObstructionAt) :
    model.DirectStructuralLinearReplicationObstructionExplanationAt := by
  rcases result with
    ⟨setup, unique, linearOutput, mismatch, _excluded⟩
  apply satisfied_necessitating_constraint_yields_structural_explanation
  · exact
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, setup, unique, linearOutput, mismatch⟩
  · exact model.selected_linear_replication_constraint_necessitates_exclusion

/--
A realized source derivation plus the raw technical route satisfies the source
constraint and invokes the same substantive necessity proof, without a
completed obstruction bundle.
-/
theorem source_derivation_and_technical_route_realize_structural_replication_obstruction
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : model.TechnicalRouteApplicable) :
    model.DirectSourceStructuralLinearReplicationObstructionExplanationAt
      sourceDerivation derivationObtains := by
  rcases route with
    ⟨setup, unique, linearityCalculation, mismatchCalculation⟩
  have linearOutput := linearityCalculation setup
  have mismatch := mismatchCalculation setup
  apply satisfied_necessitating_constraint_yields_structural_explanation
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, setup, unique, linearOutput, mismatch⟩
  · intro candidate satisfied
    exact
      model.selected_linear_replication_constraint_necessitates_exclusion
        candidate satisfied.2.2.2.2

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_replication_explanation_exposes_derivation
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      model.DirectSourceStructuralLinearReplicationObstructionExplanationAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary linear
replication obstruction. The same substantive linearity-and-mismatch
constraint remains satisfied and necessitates the same exclusion phenomenon.
-/
theorem
    source_structural_replication_explanation_entails_ordinary_explanation
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      model.DirectSourceStructuralLinearReplicationObstructionExplanationAt
        sourceDerivation derivationObtains) :
    model.DirectStructuralLinearReplicationObstructionExplanationAt := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact
    ⟨model.selectedLinearReplicationConstraint, satisfied.2.2.2.2,
      model.selected_linear_replication_constraint_necessitates_exclusion⟩

/-- A source-sensitive explanation entails its selected exclusion. -/
theorem source_structural_replication_explanation_entails_exclusion
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      model.DirectSourceStructuralLinearReplicationObstructionExplanationAt
        sourceDerivation derivationObtains) :
    ¬model.ArbitraryStateReplicator := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (model.toSourceStructuralExplanationContext
        sourceDerivation derivationObtains)
      model model.selectedArbitraryStateReplicationExclusionPhenomenon
        model.regime explanation
  exact obtains.2.2.2.2.2.2.2.2

end LinearStateReplicationModel

namespace LinearStateReplicationContext

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {State : Type uState}
  {Device : Type uDevice}
  {MachineState : Type uMachineState}
  {Output : Type uOutput}
  {Regime : Type uRegime}
  (context : LinearStateReplicationContext
    Description System State Device MachineState Output Regime)

def modelAt
    (description : Description)
    (system : System)
    (firstBasisState secondBasisState superposedState : State)
    (device : Device)
    (readyMachineState : MachineState)
    (linearOutput : Output)
    (regime : Regime) :
    LinearStateReplicationModel
      Description System State Device MachineState Output Regime :=
  {
    description := description
    system := system
    firstBasisState := firstBasisState
    secondBasisState := secondBasisState
    superposedState := superposedState
    device := device
    readyMachineState := readyMachineState
    linearOutput := linearOutput
    regime := regime
    cloneOutput := context.cloneOutput
    validAt := context.validity.validAt
    stateOfAt := context.stateOfAt
    statesDistinctAt := context.statesDistinctAt
    nontrivialSuperpositionAt := context.nontrivialSuperpositionAt
    deviceReadyAt := context.deviceReadyAt
    linearEvolutionAt := context.linearEvolutionAt
    evolvesToAt := context.evolvesToAt
    copiesStateAt := context.copiesStateAt
  }

/--
The unique replication model fixed by the context's nine selected indices,
copy-output function, and eight route-used relation families.
-/
def selectedModel :
    LinearStateReplicationModel
      Description System State Device MachineState Output Regime :=
  context.modelAt context.selectedDescription context.selectedSystem
    context.selectedFirstBasisState context.selectedSecondBasisState
      context.selectedSuperposedState context.selectedDevice
        context.selectedReadyMachineState context.selectedLinearOutput
          context.selectedRegime

/-- Exact retention of every selected index, function, and relation family. -/
def SelectedLinearReplicationSemanticsAt
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime) : Prop :=
  model = context.selectedModel

/--
Exact selected semantics together with the inhabited deterministic two-state
replication setup used by both source papers. Calculated superposition outputs,
their mismatch, and the obstruction conclusion are not grounding inputs.
-/
def SelectedLinearReplicationSetupAt
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime) : Prop :=
  context.SelectedLinearReplicationSemanticsAt model ∧
    model.SelectedReplicationSetup ∧ model.SelectedEvolutionOutputUnique

def SelectedReplicationSetupAt
    (_context : LinearStateReplicationContext
      Description System State Device MachineState Output Regime)
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime) : Prop :=
  model.SelectedReplicationSetup

def PairwiseDistinctSelectedStatesAt
    (_context : LinearStateReplicationContext
      Description System State Device MachineState Output Regime)
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime) : Prop :=
  model.PairwiseDistinctSelectedStates

def SelectedEvolutionOutputUniqueAt
    (_context : LinearStateReplicationContext
      Description System State Device MachineState Output Regime)
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime) : Prop :=
  model.SelectedEvolutionOutputUnique

def SuperpositionLinearityCalculationAt
    (_context : LinearStateReplicationContext
      Description System State Device MachineState Output Regime)
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime) : Prop :=
  model.SuperpositionLinearityCalculation

def SuperpositionOutputMismatchCalculationAt
    (_context : LinearStateReplicationContext
      Description System State Device MachineState Output Regime)
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime) : Prop :=
  model.SuperpositionOutputMismatchCalculation

def ArbitraryStateReplicatorAt
    (_context : LinearStateReplicationContext
      Description System State Device MachineState Output Regime)
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime) : Prop :=
  model.ArbitraryStateReplicator

def LinearReplicationObstructionRouteApplicableAt
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime) : Prop :=
  context.SelectedLinearReplicationSemanticsAt model ∧
    model.TechnicalRouteApplicable

/-- Direct selected physical result; the implication-valued route is derivable. -/
def EstablishedLinearStateReplicationObstructionAt
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime) : Prop :=
  context.SelectedLinearReplicationSemanticsAt model ∧
    model.NonvacuousLinearStateReplicationObstructionAt

def replicationTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime) :
    LinearStateReplicationTheory
      Theory Description System State Device MachineState Output Regime :=
  ⟨theory, model⟩

def replicationWorldAt
    {World : Type uWorld}
    (world : World)
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime) :
    LinearStateReplicationWorld
      World Description System State Device MachineState Output Regime :=
  ⟨world, model⟩

def SharedClaimHoldsAt
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime) :
    LinearStateReplicationClaim → Prop
  | .selectedLinearReplicationSemantics =>
      context.SelectedLinearReplicationSemanticsAt model
  | .selectedReplicationSetup =>
      context.SelectedReplicationSetupAt model
  | .pairwiseDistinctSelectedStates =>
      context.PairwiseDistinctSelectedStatesAt model
  | .twoBasisStatesReplicated =>
      model.ReplicatesSelectedStateAt model.firstBasisState ∧
        model.ReplicatesSelectedStateAt model.secondBasisState
  | .selectedEvolutionOutputUnique =>
      context.SelectedEvolutionOutputUniqueAt model
  | .superpositionLinearityCalculation =>
      context.SuperpositionLinearityCalculationAt model
  | .superpositionLinearOutput =>
      model.evolvesToAt model.device model.superposedState
        model.readyMachineState model.linearOutput model.regime
  | .superpositionOutputMismatchCalculation =>
      context.SuperpositionOutputMismatchCalculationAt model
  | .superpositionOutputMismatch =>
      model.linearOutput ≠ model.cloneOutput model.superposedState
  | .routeApplicable =>
      context.LinearReplicationObstructionRouteApplicableAt model
  | .arbitraryStateReplicationExcluded =>
      ¬context.ArbitraryStateReplicatorAt model
  | .establishedLinearReplicationObstruction =>
      context.EstablishedLinearStateReplicationObstructionAt model

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      LinearStateReplicationInterpretation
        Theory World Description System State Device MachineState Output
          Regime) :
    TheoryModelContext
      (LinearStateReplicationWorld
        World Description System State Device MachineState Output Regime)
      (LinearStateReplicationTheory
        Theory Description System State Device MachineState Output Regime)
      (LinearStateReplicationModel
        Description System State Device MachineState Output Regime)
      LinearStateReplicationClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.SelectedLinearReplicationSetupAt model ∧
        interpretation.theoryUsesLinearReplicationModel
          theoryUse.theory model
  represents model representedWorld _ :=
    representedWorld.model = model ∧
      context.SelectedLinearReplicationSetupAt model ∧
        interpretation.linearReplicationModelRepresentsWorld
          model representedWorld.world
  modelEntails model claim _ :=
    context.SelectedLinearReplicationSemanticsAt model ∧
      context.SharedClaimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesLinearReplicationModel
        theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.linearReplicationModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      LinearStateReplicationInterpretation
        Theory World Description System State Device MachineState Output
          Regime)
    (theory : Theory) (world : World)
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime) : Prop :=
  let theoryUse := replicationTheoryAt theory model
  let representedWorld := replicationWorldAt world model
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory model theoryUse ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound model representedWorld ())

def TheoryModelGroundedLinearStateReplicationObstructionAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      LinearStateReplicationInterpretation
        Theory World Description System State Device MachineState Output
          Regime)
    (theory : Theory) (world : World)
    (model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime) : Prop :=
  context.EstablishedLinearStateReplicationObstructionAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_uniqueness_and_calculations_make_route_applicable
    {model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime}
    (selected : context.SelectedLinearReplicationSemanticsAt model)
    (setup : context.SelectedReplicationSetupAt model)
    (unique : context.SelectedEvolutionOutputUniqueAt model)
    (linearityCalculation :
      context.SuperpositionLinearityCalculationAt model)
    (mismatchCalculation :
      context.SuperpositionOutputMismatchCalculationAt model) :
    context.LinearReplicationObstructionRouteApplicableAt model :=
  ⟨selected, setup, unique, linearityCalculation, mismatchCalculation⟩

/--
This is the shared substantive deduction. It uses the exact linear output,
the exact required copy output, and uniqueness of the selected deterministic
evolution; copying the two basis states alone is insufficient.
-/
theorem technical_route_excludes_arbitrary_state_replication
    {model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime}
    (route : model.TechnicalRouteApplicable) :
    ¬context.ArbitraryStateReplicatorAt model := by
  rcases route with
    ⟨setup, unique, linearityCalculation, mismatchCalculation⟩
  have linearEvolution := linearityCalculation setup
  have mismatch := mismatchCalculation setup
  intro arbitraryReplication
  have requiredEvolution :=
    arbitraryReplication model.superposedState setup.2.2.2.2.1
  have equalOutputs :=
    unique model.linearOutput (model.cloneOutput model.superposedState)
      linearEvolution requiredEvolution.1
  exact mismatch equalOutputs

/--
Actual source-calculated outputs, rather than implication-valued calculation
objects, are sufficient for the physical obstruction once setup and
deterministic output uniqueness hold.
-/
theorem setup_uniqueness_and_outputs_exclude_arbitrary_state_replication
    {model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime}
    (setup : context.SelectedReplicationSetupAt model)
    (unique : context.SelectedEvolutionOutputUniqueAt model)
    (linearOutput :
      model.evolvesToAt model.device model.superposedState
        model.readyMachineState model.linearOutput model.regime)
    (mismatch :
      model.linearOutput ≠ model.cloneOutput model.superposedState) :
    ¬context.ArbitraryStateReplicatorAt model := by
  intro arbitraryReplication
  have requiredEvolution :=
    arbitraryReplication model.superposedState setup.2.2.2.2.1
  have equalOutputs :=
    unique model.linearOutput (model.cloneOutput model.superposedState)
      linearOutput requiredEvolution.1
  exact mismatch equalOutputs

theorem selected_setup_uniqueness_and_outputs_establish_obstruction
    {model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime}
    (selected : context.SelectedLinearReplicationSemanticsAt model)
    (setup : context.SelectedReplicationSetupAt model)
    (unique : context.SelectedEvolutionOutputUniqueAt model)
    (linearOutput :
      model.evolvesToAt model.device model.superposedState
        model.readyMachineState model.linearOutput model.regime)
    (mismatch :
      model.linearOutput ≠ model.cloneOutput model.superposedState) :
    context.EstablishedLinearStateReplicationObstructionAt model :=
  ⟨selected, setup, unique, linearOutput, mismatch,
    context.setup_uniqueness_and_outputs_exclude_arbitrary_state_replication
      setup unique linearOutput mismatch⟩

theorem applicable_route_establishes_linear_replication_obstruction
    {model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime}
    (applicable :
      context.LinearReplicationObstructionRouteApplicableAt model) :
    context.EstablishedLinearStateReplicationObstructionAt model := by
  have linearOutput := applicable.2.2.2.1 applicable.2.1
  have mismatch := applicable.2.2.2.2 applicable.2.1
  exact
    ⟨applicable.1, applicable.2.1, applicable.2.2.1,
      linearOutput, mismatch,
      context.technical_route_excludes_arbitrary_state_replication
        applicable.2⟩

theorem established_obstruction_iff_selected_and_nonvacuous
    {model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime} :
    context.EstablishedLinearStateReplicationObstructionAt model ↔
      context.SelectedLinearReplicationSemanticsAt model ∧
        model.NonvacuousLinearStateReplicationObstructionAt :=
  Iff.rfl

/-- Strip only the exact-selection certificate from an established result. -/
theorem established_obstruction_exhibits_nonvacuous_linear_state_replication_obstruction
    {model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime}
    (established :
      context.EstablishedLinearStateReplicationObstructionAt model) :
    model.NonvacuousLinearStateReplicationObstructionAt :=
  established.2

theorem established_obstruction_realizes_structural_explanation
    {model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime}
    (established :
      context.EstablishedLinearStateReplicationObstructionAt model) :
    model.DirectStructuralLinearReplicationObstructionExplanationAt :=
  model.nonvacuous_linear_replication_obstruction_realizes_structural_explanation
    established.2

theorem established_obstruction_exposes_selected_semantics
    {model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime}
    (established :
      context.EstablishedLinearStateReplicationObstructionAt model) :
    context.SelectedLinearReplicationSemanticsAt model :=
  established.1

theorem established_obstruction_exposes_complete_route
    {model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime}
    (established :
      context.EstablishedLinearStateReplicationObstructionAt model) :
    context.LinearReplicationObstructionRouteApplicableAt model := by
  refine ⟨established.1, established.2.1, established.2.2.1, ?_, ?_⟩
  · intro _setup
    exact established.2.2.2.1
  · intro _setup
    exact established.2.2.2.2.1

theorem established_obstruction_exposes_replication_setup
    {model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime}
    (established :
      context.EstablishedLinearStateReplicationObstructionAt model) :
    context.SelectedReplicationSetupAt model :=
  established.2.1

theorem established_obstruction_exposes_pairwise_distinct_selected_states
    {model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime}
    (established :
      context.EstablishedLinearStateReplicationObstructionAt model) :
    context.PairwiseDistinctSelectedStatesAt model :=
  established.2.1.2.1

theorem established_obstruction_exposes_two_basis_replications
    {model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime}
    (established :
      context.EstablishedLinearStateReplicationObstructionAt model) :
    model.ReplicatesSelectedStateAt model.firstBasisState ∧
      model.ReplicatesSelectedStateAt model.secondBasisState :=
  ⟨established.2.1.2.2.2.2.2.2.2.1,
    established.2.1.2.2.2.2.2.2.2.2⟩

theorem established_obstruction_exposes_output_uniqueness
    {model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime}
    (established :
      context.EstablishedLinearStateReplicationObstructionAt model) :
    context.SelectedEvolutionOutputUniqueAt model :=
  established.2.2.1

theorem established_obstruction_exposes_linearity_calculation
    {model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime}
    (established :
      context.EstablishedLinearStateReplicationObstructionAt model) :
    context.SuperpositionLinearityCalculationAt model := by
  intro _setup
  exact established.2.2.2.1

theorem established_obstruction_exposes_output_mismatch_calculation
    {model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime}
    (established :
      context.EstablishedLinearStateReplicationObstructionAt model) :
    context.SuperpositionOutputMismatchCalculationAt model := by
  intro _setup
  exact established.2.2.2.2.1

theorem established_obstruction_exposes_linear_superposition_output
    {model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime}
    (established :
      context.EstablishedLinearStateReplicationObstructionAt model) :
    model.evolvesToAt model.device model.superposedState
      model.readyMachineState model.linearOutput model.regime :=
  established.2.2.2.1

theorem established_obstruction_exposes_superposition_output_mismatch
    {model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime}
    (established :
      context.EstablishedLinearStateReplicationObstructionAt model) :
    model.linearOutput ≠ model.cloneOutput model.superposedState :=
  established.2.2.2.2.1

theorem established_obstruction_excludes_arbitrary_state_replication
    {model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime}
    (established :
      context.EstablishedLinearStateReplicationObstructionAt model) :
    ¬context.ArbitraryStateReplicatorAt model :=
  established.2.2.2.2.2

theorem established_obstruction_realizes_every_shared_claim
    {model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime}
    (established :
      context.EstablishedLinearStateReplicationObstructionAt model) :
    ∀ claim, context.SharedClaimHoldsAt model claim := by
  intro claim
  cases claim with
  | selectedLinearReplicationSemantics => exact established.1
  | selectedReplicationSetup => exact established.2.1
  | pairwiseDistinctSelectedStates => exact established.2.1.2.1
  | twoBasisStatesReplicated =>
      exact context.established_obstruction_exposes_two_basis_replications
        established
  | selectedEvolutionOutputUnique => exact established.2.2.1
  | superpositionLinearityCalculation =>
      exact context.established_obstruction_exposes_linearity_calculation
        established
  | superpositionLinearOutput => exact established.2.2.2.1
  | superpositionOutputMismatchCalculation =>
      exact context.established_obstruction_exposes_output_mismatch_calculation
        established
  | superpositionOutputMismatch => exact established.2.2.2.2.1
  | routeApplicable =>
      exact context.established_obstruction_exposes_complete_route established
  | arbitraryStateReplicationExcluded => exact established.2.2.2.2.2
  | establishedLinearReplicationObstruction => exact established

/--
Ground an exactly selected inhabited deterministic two-state setup through
paper-local theory use, world representation, and conditional claim transfer.
No superposition calculation, calculated output, mismatch, or obstruction is
used.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      LinearStateReplicationInterpretation
        Theory World Description System State Device MachineState Output
          Regime)
    {theory : Theory} {world : World}
    {model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime}
    (selectedSetup : context.SelectedLinearReplicationSetupAt model)
    (theoryUse :
      interpretation.theoryUsesLinearReplicationModel theory model)
    (worldRepresentation :
      interpretation.linearReplicationModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (replicationTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (replicationWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelClaim
      exact ⟨theoryUse, theoryTransfer claim modelClaim.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelClaim
      exact ⟨worldRepresentation, worldTransfer claim modelClaim.2⟩

theorem theory_model_grounding_exposes_selected_setup
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      LinearStateReplicationInterpretation
        Theory World Description System State Device MachineState Output
          Regime}
    {theory : Theory} {world : World}
    {model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedLinearReplicationSetupAt model :=
  grounding.1.1.2.1

theorem established_obstruction_and_grounding_establish_grounded_obstruction
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      LinearStateReplicationInterpretation
        Theory World Description System State Device MachineState Output
          Regime)
    {theory : Theory} {world : World}
    {model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime}
    (established :
      context.EstablishedLinearStateReplicationObstructionAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedLinearStateReplicationObstructionAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_obstruction_exposes_complete_technical_route
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      LinearStateReplicationInterpretation
        Theory World Description System State Device MachineState Output
          Regime)
    {theory : Theory} {world : World}
    {model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime}
    (grounded :
      context.TheoryModelGroundedLinearStateReplicationObstructionAt
        interpretation theory world model) :
    context.LinearReplicationObstructionRouteApplicableAt model :=
  context.established_obstruction_exposes_complete_route grounded.1

theorem grounded_obstruction_exposes_pairwise_distinct_selected_states
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      LinearStateReplicationInterpretation
        Theory World Description System State Device MachineState Output
          Regime)
    {theory : Theory} {world : World}
    {model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime}
    (grounded :
      context.TheoryModelGroundedLinearStateReplicationObstructionAt
        interpretation theory world model) :
    context.PairwiseDistinctSelectedStatesAt model :=
  context.established_obstruction_exposes_pairwise_distinct_selected_states
    grounded.1

theorem grounded_obstruction_exposes_theory_and_world_bridges
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      LinearStateReplicationInterpretation
        Theory World Description System State Device MachineState Output
          Regime)
    {theory : Theory} {world : World}
    {model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime}
    (grounded :
      context.TheoryModelGroundedLinearStateReplicationObstructionAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_obstruction_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      LinearStateReplicationInterpretation
        Theory World Description System State Device MachineState Output
          Regime)
    {theory : Theory} {world : World}
    {model : LinearStateReplicationModel
      Description System State Device MachineState Output Regime}
    (grounded :
      context.TheoryModelGroundedLinearStateReplicationObstructionAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (replicationTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (replicationWorldAt world model) claim () := by
  intro claim
  have modelClaim :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1,
      context.established_obstruction_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨grounded.2.1.2 claim modelClaim,
      grounded.2.2.2 claim modelClaim⟩

namespace Countermodels

/--
A one-state context can declare its paper-local distinction and
superposition predicates true. Literal state equality still prevents it from
being a three-state no-cloning setup.
-/
def nominallyDistinctCollapsedStateContext :
    LinearStateReplicationContext Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedFirstBasisState := ()
  selectedSecondBasisState := ()
  selectedSuperposedState := ()
  selectedDevice := ()
  selectedReadyMachineState := ()
  selectedLinearOutput := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  cloneOutput := fun _ => ()
  stateOfAt := fun _ _ _ => True
  statesDistinctAt := fun _ _ _ => True
  nontrivialSuperpositionAt := fun _ _ _ _ => True
  deviceReadyAt := fun _ _ _ => True
  linearEvolutionAt := fun _ _ => True
  evolvesToAt := fun _ _ _ _ _ => True
  copiesStateAt := fun _ _ _ => True

def nominallyDistinctCollapsedStateModel :=
  nominallyDistinctCollapsedStateContext.selectedModel

theorem nominal_state_predicates_do_not_supply_three_distinct_states :
    nominallyDistinctCollapsedStateModel.statesDistinctAt () () () ∧
      nominallyDistinctCollapsedStateModel.nontrivialSuperpositionAt
          () () () () ∧
        ¬nominallyDistinctCollapsedStateModel.PairwiseDistinctSelectedStates ∧
          ¬nominallyDistinctCollapsedStateModel.SelectedReplicationSetup ∧
          ¬(nominallyDistinctCollapsedStateContext
              |>.LinearReplicationObstructionRouteApplicableAt
                nominallyDistinctCollapsedStateModel) := by
  refine ⟨trivial, trivial, ?_, ?_, ?_⟩
  · intro distinct
    exact distinct.1 rfl
  · intro setup
    exact setup.2.1.1 rfl
  · intro applicable
    exact applicable.2.1.2.1.1 rfl

inductive TestState where
  | first
  | second
  | superposed
deriving DecidableEq, Repr

inductive TestOutput where
  | firstClone
  | secondClone
  | requiredSuperposedClone
  | linearSuperposed
deriving DecidableEq, Repr

def testCloneOutput : TestState → TestOutput
  | .first => .firstClone
  | .second => .secondClone
  | .superposed => .requiredSuperposedClone

def basisOnlyContext :
    LinearStateReplicationContext
      Unit Unit TestState Unit Unit TestOutput Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedFirstBasisState := .first
  selectedSecondBasisState := .second
  selectedSuperposedState := .superposed
  selectedDevice := ()
  selectedReadyMachineState := ()
  selectedLinearOutput := .linearSuperposed
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  cloneOutput := testCloneOutput
  stateOfAt := fun _ _ _ => True
  statesDistinctAt := fun left right _ => left ≠ right
  nontrivialSuperpositionAt :=
    fun state left right _ =>
      state = .superposed ∧ left = .first ∧ right = .second
  deviceReadyAt := fun _ _ _ => True
  linearEvolutionAt := fun _ _ => True
  evolvesToAt :=
    fun _ state _ output _ =>
      (state = .first ∧ output = .firstClone) ∨
        (state = .second ∧ output = .secondClone)
  copiesStateAt :=
    fun output state _ => output = testCloneOutput state

def basisOnlyModel :=
  basisOnlyContext.selectedModel

theorem copying_two_basis_states_does_not_supply_superposition_calculation :
    basisOnlyContext.SelectedReplicationSetupAt basisOnlyModel ∧
      ¬basisOnlyContext.SuperpositionLinearityCalculationAt
        basisOnlyModel := by
  constructor
  · simp [basisOnlyModel, basisOnlyContext, selectedModel, modelAt,
      SelectedReplicationSetupAt,
      LinearStateReplicationModel.SelectedReplicationSetup,
      LinearStateReplicationModel.PairwiseDistinctSelectedStates,
      LinearStateReplicationModel.ReplicatesSelectedStateAt,
      testCloneOutput]
  · intro calculation
    have setup :
        basisOnlyContext.SelectedReplicationSetupAt basisOnlyModel := by
      simp [basisOnlyModel, basisOnlyContext, selectedModel, modelAt,
        SelectedReplicationSetupAt,
        LinearStateReplicationModel.SelectedReplicationSetup,
        LinearStateReplicationModel.PairwiseDistinctSelectedStates,
        LinearStateReplicationModel.ReplicatesSelectedStateAt,
        testCloneOutput]
    have impossible := calculation setup
    simp [basisOnlyModel, basisOnlyContext, selectedModel, modelAt]
      at impossible

def matchingCloneOutput : TestState → TestOutput
  | .first => .firstClone
  | .second => .secondClone
  | .superposed => .linearSuperposed

def linearityWithoutMismatchContext :
    LinearStateReplicationContext
      Unit Unit TestState Unit Unit TestOutput Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedFirstBasisState := .first
  selectedSecondBasisState := .second
  selectedSuperposedState := .superposed
  selectedDevice := ()
  selectedReadyMachineState := ()
  selectedLinearOutput := .linearSuperposed
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  cloneOutput := matchingCloneOutput
  stateOfAt := fun _ _ _ => True
  statesDistinctAt := fun left right _ => left ≠ right
  nontrivialSuperpositionAt :=
    fun state left right _ =>
      state = .superposed ∧ left = .first ∧ right = .second
  deviceReadyAt := fun _ _ _ => True
  linearEvolutionAt := fun _ _ => True
  evolvesToAt :=
    fun _ state _ output _ =>
      (state = .first ∧ output = .firstClone) ∨
        (state = .second ∧ output = .secondClone) ∨
          (state = .superposed ∧ output = .linearSuperposed)
  copiesStateAt :=
    fun output state _ => output = matchingCloneOutput state

def linearityWithoutMismatchModel :=
  linearityWithoutMismatchContext.selectedModel

theorem linearity_and_uniqueness_do_not_supply_output_mismatch :
    linearityWithoutMismatchContext.SelectedReplicationSetupAt
        linearityWithoutMismatchModel ∧
      linearityWithoutMismatchContext.SelectedEvolutionOutputUniqueAt
          linearityWithoutMismatchModel ∧
        linearityWithoutMismatchContext.SuperpositionLinearityCalculationAt
            linearityWithoutMismatchModel ∧
          ¬(linearityWithoutMismatchContext
            |>.SuperpositionOutputMismatchCalculationAt
              linearityWithoutMismatchModel) ∧
            linearityWithoutMismatchContext.ArbitraryStateReplicatorAt
                linearityWithoutMismatchModel ∧
              ¬(linearityWithoutMismatchContext
                |>.LinearReplicationObstructionRouteApplicableAt
                  linearityWithoutMismatchModel) ∧
                ¬(linearityWithoutMismatchContext
                  |>.EstablishedLinearStateReplicationObstructionAt
                    linearityWithoutMismatchModel) := by
  have setup :
      linearityWithoutMismatchContext.SelectedReplicationSetupAt
        linearityWithoutMismatchModel := by
    simp [linearityWithoutMismatchModel, linearityWithoutMismatchContext,
      selectedModel, modelAt, SelectedReplicationSetupAt,
      LinearStateReplicationModel.SelectedReplicationSetup,
      LinearStateReplicationModel.PairwiseDistinctSelectedStates,
      LinearStateReplicationModel.ReplicatesSelectedStateAt,
      matchingCloneOutput]
  have unique :
      linearityWithoutMismatchContext.SelectedEvolutionOutputUniqueAt
        linearityWithoutMismatchModel := by
    intro output₁ output₂ firstEvolution secondEvolution
    simp [linearityWithoutMismatchModel, linearityWithoutMismatchContext,
      selectedModel, modelAt] at firstEvolution secondEvolution
    exact firstEvolution.trans secondEvolution.symm
  have linearity :
      linearityWithoutMismatchContext.SuperpositionLinearityCalculationAt
        linearityWithoutMismatchModel := by
    intro _setup
    simp [linearityWithoutMismatchModel, linearityWithoutMismatchContext,
      selectedModel, modelAt]
  have noMismatch :
      ¬(linearityWithoutMismatchContext
        |>.SuperpositionOutputMismatchCalculationAt
          linearityWithoutMismatchModel) := by
    intro mismatchCalculation
    exact (mismatchCalculation setup) rfl
  have arbitrary :
      linearityWithoutMismatchContext.ArbitraryStateReplicatorAt
        linearityWithoutMismatchModel := by
    intro state _stateOf
    cases state <;>
      simp [linearityWithoutMismatchModel, linearityWithoutMismatchContext,
        selectedModel, modelAt, matchingCloneOutput]
  have noRoute :
      ¬(linearityWithoutMismatchContext
        |>.LinearReplicationObstructionRouteApplicableAt
          linearityWithoutMismatchModel) := by
    intro route
    exact noMismatch route.2.2.2.2
  refine ⟨setup, unique, linearity, noMismatch, arbitrary, noRoute, ?_⟩
  intro established
  exact noRoute
    (linearityWithoutMismatchContext
      |>.established_obstruction_exposes_complete_route established)

def nondeterministicContext :
    LinearStateReplicationContext
      Unit Unit TestState Unit Unit TestOutput Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedFirstBasisState := .first
  selectedSecondBasisState := .second
  selectedSuperposedState := .superposed
  selectedDevice := ()
  selectedReadyMachineState := ()
  selectedLinearOutput := .linearSuperposed
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  cloneOutput := testCloneOutput
  stateOfAt := fun _ _ _ => True
  statesDistinctAt := fun left right _ => left ≠ right
  nontrivialSuperpositionAt :=
    fun state left right _ =>
      state = .superposed ∧ left = .first ∧ right = .second
  deviceReadyAt := fun _ _ _ => True
  linearEvolutionAt := fun _ _ => True
  evolvesToAt := fun _ _ _ _ _ => True
  copiesStateAt :=
    fun output state _ => output = testCloneOutput state

def nondeterministicModel :=
  nondeterministicContext.selectedModel

theorem basis_linearity_and_mismatch_without_output_uniqueness_allow_replication :
    nondeterministicContext.SelectedReplicationSetupAt
        nondeterministicModel ∧
      nondeterministicContext.SuperpositionLinearityCalculationAt
        nondeterministicModel ∧
      nondeterministicContext.SuperpositionOutputMismatchCalculationAt
          nondeterministicModel ∧
        nondeterministicContext.ArbitraryStateReplicatorAt
            nondeterministicModel ∧
          ¬nondeterministicContext.SelectedEvolutionOutputUniqueAt
              nondeterministicModel ∧
            ¬(nondeterministicContext
              |>.LinearReplicationObstructionRouteApplicableAt
                nondeterministicModel) ∧
              ¬(nondeterministicContext
                |>.EstablishedLinearStateReplicationObstructionAt
                  nondeterministicModel) := by
  have setup :
      nondeterministicContext.SelectedReplicationSetupAt
        nondeterministicModel := by
    simp [nondeterministicModel, nondeterministicContext, selectedModel,
      modelAt,
      SelectedReplicationSetupAt,
      LinearStateReplicationModel.SelectedReplicationSetup,
      LinearStateReplicationModel.PairwiseDistinctSelectedStates,
      LinearStateReplicationModel.ReplicatesSelectedStateAt,
      testCloneOutput]
  have linearity :
      nondeterministicContext.SuperpositionLinearityCalculationAt
        nondeterministicModel := by
    intro _setup
    trivial
  have mismatch :
      nondeterministicContext.SuperpositionOutputMismatchCalculationAt
        nondeterministicModel := by
    intro _setup
    decide
  have arbitrary :
      nondeterministicContext.ArbitraryStateReplicatorAt
        nondeterministicModel := by
    intro _state _stateOf
    exact ⟨trivial, rfl⟩
  have noUnique :
      ¬nondeterministicContext.SelectedEvolutionOutputUniqueAt
        nondeterministicModel := by
    intro unique
    have impossible :=
      unique .linearSuperposed .requiredSuperposedClone trivial trivial
    cases impossible
  have noRoute :
      ¬nondeterministicContext.LinearReplicationObstructionRouteApplicableAt
        nondeterministicModel := by
    intro route
    exact noUnique route.2.2.1
  refine ⟨setup, linearity, mismatch, arbitrary, noUnique, noRoute, ?_⟩
  intro established
  exact noRoute
    (nondeterministicContext
      |>.established_obstruction_exposes_complete_route established)

def deterministicContext :
    LinearStateReplicationContext
      Unit Unit TestState Unit Unit TestOutput Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedFirstBasisState := .first
  selectedSecondBasisState := .second
  selectedSuperposedState := .superposed
  selectedDevice := ()
  selectedReadyMachineState := ()
  selectedLinearOutput := .linearSuperposed
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  cloneOutput := testCloneOutput
  stateOfAt := fun _ _ _ => True
  statesDistinctAt := fun left right _ => left ≠ right
  nontrivialSuperpositionAt :=
    fun state left right _ =>
      state = .superposed ∧ left = .first ∧ right = .second
  deviceReadyAt := fun _ _ _ => True
  linearEvolutionAt := fun _ _ => True
  evolvesToAt :=
    fun _ state _ output _ =>
      (state = .first ∧ output = .firstClone) ∨
        (state = .second ∧ output = .secondClone) ∨
          (state = .superposed ∧ output = .linearSuperposed)
  copiesStateAt :=
    fun output state _ => output = testCloneOutput state

def deterministicModel :=
  deterministicContext.selectedModel

def completedDeterministicObstruction :
    deterministicContext.EstablishedLinearStateReplicationObstructionAt
      deterministicModel := by
  apply
    deterministicContext
      |>.applicable_route_establishes_linear_replication_obstruction
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp [deterministicModel, deterministicContext, selectedModel, modelAt,
      LinearStateReplicationModel.SelectedReplicationSetup,
      LinearStateReplicationModel.PairwiseDistinctSelectedStates,
      LinearStateReplicationModel.ReplicatesSelectedStateAt,
      testCloneOutput]
  · intro output₁ output₂ firstEvolution secondEvolution
    simp [deterministicModel, deterministicContext, selectedModel, modelAt]
      at firstEvolution
    simp [deterministicModel, deterministicContext, selectedModel, modelAt]
      at secondEvolution
    exact firstEvolution.trans secondEvolution.symm
  · intro _setup
    simp [deterministicModel, deterministicContext, selectedModel, modelAt]
  · intro _setup
    decide

def outputsWithoutSetupContext :
    LinearStateReplicationContext
      Unit Unit TestState Unit Unit TestOutput Unit :=
  { deterministicContext with
      validity := { validAt := fun _ _ => False } }

def outputsWithoutSetupModel :=
  outputsWithoutSetupContext.selectedModel

theorem completed_replication_outputs_without_setup_do_not_reconstruct_route :
    ¬outputsWithoutSetupContext.SelectedReplicationSetupAt
        outputsWithoutSetupModel ∧
      outputsWithoutSetupContext.SuperpositionLinearityCalculationAt
          outputsWithoutSetupModel ∧
        (outputsWithoutSetupContext
          |>.SuperpositionOutputMismatchCalculationAt
            outputsWithoutSetupModel) ∧
          outputsWithoutSetupModel.evolvesToAt
              outputsWithoutSetupModel.device
              outputsWithoutSetupModel.superposedState
              outputsWithoutSetupModel.readyMachineState
              outputsWithoutSetupModel.linearOutput
              outputsWithoutSetupModel.regime ∧
            outputsWithoutSetupModel.linearOutput ≠
                outputsWithoutSetupModel.cloneOutput
                  outputsWithoutSetupModel.superposedState ∧
              ¬outputsWithoutSetupContext.ArbitraryStateReplicatorAt
                  outputsWithoutSetupModel ∧
                ¬(outputsWithoutSetupContext
                  |>.LinearReplicationObstructionRouteApplicableAt
                    outputsWithoutSetupModel) ∧
                  ¬(outputsWithoutSetupModel
                    |>.NonvacuousLinearStateReplicationObstructionAt) ∧
                  ¬(outputsWithoutSetupContext
                    |>.EstablishedLinearStateReplicationObstructionAt
                      outputsWithoutSetupModel) := by
  have noSetup :
      ¬outputsWithoutSetupContext.SelectedReplicationSetupAt
        outputsWithoutSetupModel := by
    simp [outputsWithoutSetupModel, outputsWithoutSetupContext,
      deterministicContext, selectedModel, modelAt, SelectedReplicationSetupAt,
      LinearStateReplicationModel.SelectedReplicationSetup,
      LinearStateReplicationModel.PairwiseDistinctSelectedStates]
  have linearity :
      outputsWithoutSetupContext.SuperpositionLinearityCalculationAt
        outputsWithoutSetupModel := by
    intro setup
    exact (noSetup setup).elim
  have mismatchCalculation :
      outputsWithoutSetupContext
        |>.SuperpositionOutputMismatchCalculationAt
          outputsWithoutSetupModel := by
    intro setup
    exact (noSetup setup).elim
  have linearOutput :
      outputsWithoutSetupModel.evolvesToAt
        outputsWithoutSetupModel.device
        outputsWithoutSetupModel.superposedState
        outputsWithoutSetupModel.readyMachineState
        outputsWithoutSetupModel.linearOutput
        outputsWithoutSetupModel.regime := by
    simp [outputsWithoutSetupModel, outputsWithoutSetupContext,
      deterministicContext, selectedModel, modelAt]
  have mismatch :
      outputsWithoutSetupModel.linearOutput ≠
        outputsWithoutSetupModel.cloneOutput
          outputsWithoutSetupModel.superposedState := by
    decide
  have noArbitrary :
      ¬outputsWithoutSetupContext.ArbitraryStateReplicatorAt
        outputsWithoutSetupModel := by
    intro arbitrary
    have requiredEvolution := arbitrary .superposed trivial
    simp [outputsWithoutSetupModel, outputsWithoutSetupContext,
      deterministicContext, selectedModel, modelAt, testCloneOutput]
      at requiredEvolution
  have noRoute :
      ¬(outputsWithoutSetupContext
        |>.LinearReplicationObstructionRouteApplicableAt
          outputsWithoutSetupModel) := by
    intro route
    exact noSetup route.2.1
  have noDirect :
      ¬(outputsWithoutSetupModel
        |>.NonvacuousLinearStateReplicationObstructionAt) := by
    intro direct
    exact noSetup direct.1
  refine
    ⟨noSetup, linearity, mismatchCalculation, linearOutput, mismatch,
      noArbitrary, noRoute, noDirect, ?_⟩
  intro established
  exact noSetup established.2.1

/-!
The selected superposition output, mismatch, and arbitrary-replication
exclusion can all obtain in an invalid description. The phenomenon therefore
does not reconstruct the inhabited linear-replication constraint that would
structurally explain it.
-/
theorem
    replication_exclusion_without_valid_linearity_setup_does_not_realize_structural_explanation :
    let model := outputsWithoutSetupModel
    let structural := model.toStructuralExplanationContext
    structural.phenomenonObtains model
        model.selectedArbitraryStateReplicationExclusionPhenomenon
          model.regime ∧
      ¬model.DirectStructuralLinearReplicationObstructionExplanationAt := by
  dsimp only
  have outputs :=
    completed_replication_outputs_without_setup_do_not_reconstruct_route
  have noSetup := outputs.1
  have noArbitrary := outputs.2.2.2.2.2.1
  constructor
  · exact
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, noArbitrary⟩
  · intro explanation
    rcases explanation with ⟨constraint, satisfies, _necessitates⟩
    rcases satisfies with
      ⟨_candidateEq, _constraintEq, _regimeEq, _descriptionEq, _systemEq,
        _firstEq, _secondEq, _superposedEq, _deviceEq, _machineEq,
        _linearOutputEq, _requiredOutputEq, _constraintRegimeEq, setup,
        _unique, _linearOutput, _mismatch⟩
    exact noSetup setup

def allReplicationClaimsDeclaredTrue :
    LinearStateReplicationInterpretation
      Unit Unit Unit Unit TestState Unit Unit TestOutput Unit where
  theoryUsesLinearReplicationModel := fun _ _ => True
  linearReplicationModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem false_replication_setup_cannot_supply_theory_model_grounding :
    ¬outputsWithoutSetupContext.TheoryModelGroundingAt
      allReplicationClaimsDeclaredTrue () () outputsWithoutSetupModel := by
  intro grounding
  have selectedSetup :=
    outputsWithoutSetupContext
      |>.theory_model_grounding_exposes_selected_setup grounding
  exact
    completed_replication_outputs_without_setup_do_not_reconstruct_route.1
      selectedSetup.2.1

def selectedGroundingWithoutReplicationRoute :
    basisOnlyContext.TheoryModelGroundingAt
      allReplicationClaimsDeclaredTrue () () basisOnlyModel := by
  apply
    basisOnlyContext
      |>.theory_model_inputs_establish_grounding
        allReplicationClaimsDeclaredTrue
  · refine
      ⟨rfl,
        copying_two_basis_states_does_not_supply_superposition_calculation.1,
        ?_⟩
    intro output₁ output₂ firstEvolution _secondEvolution
    simp [basisOnlyModel, basisOnlyContext, selectedModel, modelAt]
      at firstEvolution
  · trivial
  · trivial
  · intro _claim _modelClaim
    trivial
  · intro _claim _modelClaim
    trivial

theorem theory_model_grounding_does_not_supply_replication_route :
    basisOnlyContext.TheoryModelGroundingAt
        allReplicationClaimsDeclaredTrue () () basisOnlyModel ∧
      ¬basisOnlyContext.LinearReplicationObstructionRouteApplicableAt
        basisOnlyModel := by
  exact
    ⟨selectedGroundingWithoutReplicationRoute,
      fun route =>
        copying_two_basis_states_does_not_supply_superposition_calculation.2
          route.2.2.2.1⟩

theorem theory_and_world_claims_do_not_reconstruct_replication_route :
    let semantics :=
      basisOnlyContext.toTheoryModelContext allReplicationClaimsDeclaredTrue
    (∀ claim,
      semantics.theoryEntails
        (replicationTheoryAt () basisOnlyModel) claim ()) ∧
      (∀ claim,
        semantics.trueIn
          (replicationWorldAt () basisOnlyModel) claim ()) ∧
        ¬basisOnlyContext.LinearReplicationObstructionRouteApplicableAt
          basisOnlyModel := by
  dsimp
  constructor
  · intro claim
    exact ⟨trivial, trivial⟩
  · constructor
    · intro claim
      exact ⟨trivial, trivial⟩
    · intro route
      exact
        copying_two_basis_states_does_not_supply_superposition_calculation.2
          route.2.2.2.1

def rejectedReplicationInterpretation :
    LinearStateReplicationInterpretation
      Unit Unit Unit Unit TestState Unit Unit TestOutput Unit where
  theoryUsesLinearReplicationModel := fun _ _ => True
  linearReplicationModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => True

theorem completed_obstruction_does_not_supply_theory_model_grounding :
    deterministicContext.EstablishedLinearStateReplicationObstructionAt
        deterministicModel ∧
      ¬deterministicContext.TheoryModelGroundingAt
        rejectedReplicationInterpretation () () deterministicModel := by
  refine ⟨completedDeterministicObstruction, ?_⟩
  intro grounding
  have modelClaim :
      (deterministicContext.toTheoryModelContext
        rejectedReplicationInterpretation).modelEntails
          deterministicModel .selectedLinearReplicationSemantics () :=
    ⟨completedDeterministicObstruction.1,
      completedDeterministicObstruction.1⟩
  exact
    (grounding.1.2 .selectedLinearReplicationSemantics modelClaim).2

/--
A finite source-shaped realization of the no-replication route. Three
literally distinct states have separate required clone outputs; linearity
produces a fourth output for the superposed state, and deterministic evolution
does not also produce its required clone output.
-/
def routeActiveContext :
    LinearStateReplicationContext
      Bool Bool TestState Bool Bool TestOutput Bool where
  selectedDescription := false
  selectedSystem := false
  selectedFirstBasisState := .first
  selectedSecondBasisState := .second
  selectedSuperposedState := .superposed
  selectedDevice := false
  selectedReadyMachineState := false
  selectedLinearOutput := .linearSuperposed
  selectedRegime := false
  validity := {
    validAt := fun description regime =>
      description = false ∧ regime = false
  }
  cloneOutput := testCloneOutput
  stateOfAt := fun _state system regime =>
    system = false ∧ regime = false
  statesDistinctAt := fun left right regime =>
    left ≠ right ∧ regime = false
  nontrivialSuperpositionAt := fun state left right regime =>
    state = .superposed ∧ left = .first ∧ right = .second ∧
      regime = false
  deviceReadyAt := fun device ready regime =>
    device = false ∧ ready = false ∧ regime = false
  linearEvolutionAt := fun device regime =>
    device = false ∧ regime = false
  evolvesToAt := fun device state ready output regime =>
    device = false ∧ ready = false ∧ regime = false ∧
      ((state = .first ∧ output = .firstClone) ∨
        (state = .second ∧ output = .secondClone) ∨
          (state = .superposed ∧ output = .linearSuperposed))
  copiesStateAt := fun output state regime =>
    output = testCloneOutput state ∧ regime = false

def routeActiveModel :
    LinearStateReplicationModel
      Bool Bool TestState Bool Bool TestOutput Bool :=
  routeActiveContext.selectedModel

def routeActiveRoute :
    routeActiveContext.LinearReplicationObstructionRouteApplicableAt
      routeActiveModel := by
  apply routeActiveContext.setup_uniqueness_and_calculations_make_route_applicable
  · rfl
  · simp [routeActiveModel, routeActiveContext, selectedModel, modelAt,
      SelectedReplicationSetupAt,
      LinearStateReplicationModel.SelectedReplicationSetup,
      LinearStateReplicationModel.PairwiseDistinctSelectedStates,
      LinearStateReplicationModel.ReplicatesSelectedStateAt,
      testCloneOutput]
  · intro output₁ output₂ firstEvolution secondEvolution
    simp [routeActiveModel, routeActiveContext, selectedModel, modelAt]
      at firstEvolution secondEvolution
    exact firstEvolution.trans secondEvolution.symm
  · intro _setup
    simp [routeActiveModel, routeActiveContext, selectedModel, modelAt]
  · intro _setup
    decide

def routeActiveEstablished :
    routeActiveContext.EstablishedLinearStateReplicationObstructionAt
      routeActiveModel :=
  routeActiveContext
    |>.applicable_route_establishes_linear_replication_obstruction
      routeActiveRoute

theorem route_active_model_realizes_nonvacuous_linear_state_replication_obstruction :
    routeActiveModel.NonvacuousLinearStateReplicationObstructionAt :=
  routeActiveContext
    |>.established_obstruction_exhibits_nonvacuous_linear_state_replication_obstruction
      routeActiveEstablished

/--
The completed obstruction, its exact route, and the exclusion phenomenon do
not reconstruct an independent paper-local derivation.
-/
theorem
    completed_obstruction_and_route_without_source_derivation_have_no_source_structural_explanation :
    routeActiveContext.EstablishedLinearStateReplicationObstructionAt
        routeActiveModel ∧
      routeActiveContext.LinearReplicationObstructionRouteApplicableAt
          routeActiveModel ∧
        ((routeActiveModel.toSourceStructuralExplanationContext
            () (fun _ : Unit => False))
          |>.phenomenonObtains routeActiveModel
            routeActiveModel.selectedArbitraryStateReplicationExclusionPhenomenon
              routeActiveModel.regime) ∧
          ¬(routeActiveModel
            |>.DirectSourceStructuralLinearReplicationObstructionExplanationAt
              () (fun _ : Unit => False)) := by
  have noArbitrary : ¬routeActiveModel.ArbitraryStateReplicator :=
    routeActiveEstablished.2.2.2.2.2
  have phenomenon :
      (routeActiveModel.toSourceStructuralExplanationContext
          () (fun _ : Unit => False))
        |>.phenomenonObtains routeActiveModel
          routeActiveModel.selectedArbitraryStateReplicationExclusionPhenomenon
            routeActiveModel.regime :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, noArbitrary⟩
  have noExplanation :
      ¬(routeActiveModel
        |>.DirectSourceStructuralLinearReplicationObstructionExplanationAt
          () (fun _ : Unit => False)) := by
    intro explanation
    rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
    exact satisfies.2.2.2.1
  exact
    ⟨routeActiveEstablished, routeActiveRoute, phenomenon, noExplanation⟩

inductive DirectLinearReplicationIndex where
  | description
  | system
  | firstBasisState
  | secondBasisState
  | superposedState
  | device
  | readyMachineState
  | linearOutput
  | regime
deriving DecidableEq, Repr

def modelWithChangedDirectLinearReplicationIndex :
    DirectLinearReplicationIndex ->
      LinearStateReplicationModel
        Bool Bool TestState Bool Bool TestOutput Bool
  | .description => { routeActiveModel with description := true }
  | .system => { routeActiveModel with system := true }
  | .firstBasisState =>
      { routeActiveModel with firstBasisState := .superposed }
  | .secondBasisState =>
      { routeActiveModel with secondBasisState := .first }
  | .superposedState =>
      { routeActiveModel with superposedState := .second }
  | .device => { routeActiveModel with device := true }
  | .readyMachineState =>
      { routeActiveModel with readyMachineState := true }
  | .linearOutput =>
      { routeActiveModel with linearOutput := .requiredSuperposedClone }
  | .regime => { routeActiveModel with regime := true }

inductive DirectLinearReplicationRelation where
  | cloneOutput
  | validity
  | stateMembership
  | stateDistinction
  | nontrivialSuperposition
  | deviceReadiness
  | linearEvolution
  | evolutionOutput
  | exactCopy
deriving DecidableEq, Repr

def modelWithChangedDirectLinearReplicationRelation :
    DirectLinearReplicationRelation ->
      LinearStateReplicationModel
        Bool Bool TestState Bool Bool TestOutput Bool
  | .cloneOutput =>
      { routeActiveModel with cloneOutput := matchingCloneOutput }
  | .validity =>
      { routeActiveModel with validAt := fun _ _ => False }
  | .stateMembership =>
      { routeActiveModel with stateOfAt := fun _ _ _ => False }
  | .stateDistinction =>
      { routeActiveModel with statesDistinctAt := fun _ _ _ => False }
  | .nontrivialSuperposition =>
      { routeActiveModel with
          nontrivialSuperpositionAt := fun _ _ _ _ => False }
  | .deviceReadiness =>
      { routeActiveModel with deviceReadyAt := fun _ _ _ => False }
  | .linearEvolution =>
      { routeActiveModel with linearEvolutionAt := fun _ _ => False }
  | .evolutionOutput =>
      { routeActiveModel with evolvesToAt := fun _ _ _ _ _ => False }
  | .exactCopy =>
      { routeActiveModel with copiesStateAt := fun _ _ _ => False }

theorem all_nine_selected_linear_replication_indices_change_direct_obstruction :
    forall index : DirectLinearReplicationIndex,
      ¬(modelWithChangedDirectLinearReplicationIndex index
        |>.NonvacuousLinearStateReplicationObstructionAt) := by
  intro index
  cases index <;>
    simp [modelWithChangedDirectLinearReplicationIndex,
      LinearStateReplicationModel.NonvacuousLinearStateReplicationObstructionAt,
      LinearStateReplicationModel.SelectedReplicationSetup,
      LinearStateReplicationModel.PairwiseDistinctSelectedStates,
      LinearStateReplicationModel.ReplicatesSelectedStateAt,
      LinearStateReplicationModel.SelectedEvolutionOutputUnique,
      LinearStateReplicationModel.ArbitraryStateReplicator,
      routeActiveModel, routeActiveContext, selectedModel, modelAt,
      testCloneOutput]

theorem all_nine_linear_replication_functions_and_relations_change_direct_obstruction :
    forall relation : DirectLinearReplicationRelation,
      ¬(modelWithChangedDirectLinearReplicationRelation relation
        |>.NonvacuousLinearStateReplicationObstructionAt) := by
  intro relation
  cases relation <;>
    simp [modelWithChangedDirectLinearReplicationRelation,
      LinearStateReplicationModel.NonvacuousLinearStateReplicationObstructionAt,
      LinearStateReplicationModel.SelectedReplicationSetup,
      LinearStateReplicationModel.PairwiseDistinctSelectedStates,
      LinearStateReplicationModel.ReplicatesSelectedStateAt,
      LinearStateReplicationModel.SelectedEvolutionOutputUnique,
      LinearStateReplicationModel.ArbitraryStateReplicator,
      routeActiveModel, routeActiveContext, selectedModel, modelAt,
      testCloneOutput, matchingCloneOutput]

theorem all_nine_selected_linear_replication_indices_change_route_used_semantics :
    forall index : DirectLinearReplicationIndex,
      ¬(modelWithChangedDirectLinearReplicationIndex index
        |>.NonvacuousLinearStateReplicationObstructionAt) :=
  all_nine_selected_linear_replication_indices_change_direct_obstruction

theorem all_nine_linear_replication_functions_and_relations_change_route_used_semantics :
    forall relation : DirectLinearReplicationRelation,
      ¬(modelWithChangedDirectLinearReplicationRelation relation
        |>.NonvacuousLinearStateReplicationObstructionAt) :=
  all_nine_linear_replication_functions_and_relations_change_direct_obstruction

def sensitivityContext :
    LinearStateReplicationContext Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedSystem := false
  selectedFirstBasisState := false
  selectedSecondBasisState := false
  selectedSuperposedState := false
  selectedDevice := false
  selectedReadyMachineState := false
  selectedLinearOutput := false
  selectedRegime := false
  validity := { validAt := fun _ _ => False }
  cloneOutput := fun _ => false
  stateOfAt := fun _ _ _ => False
  statesDistinctAt := fun _ _ _ => False
  nontrivialSuperpositionAt := fun _ _ _ _ => False
  deviceReadyAt := fun _ _ _ => False
  linearEvolutionAt := fun _ _ => False
  evolvesToAt := fun _ _ _ _ _ => False
  copiesStateAt := fun _ _ _ => False

def sensitivityModel :
    LinearStateReplicationModel Bool Bool Bool Bool Bool Bool Bool :=
  sensitivityContext.selectedModel

def changedDescriptionModel :=
  { sensitivityModel with description := true }

def changedSystemModel :=
  { sensitivityModel with system := true }

def changedFirstBasisStateModel :=
  { sensitivityModel with firstBasisState := true }

def changedSecondBasisStateModel :=
  { sensitivityModel with secondBasisState := true }

def changedSuperposedStateModel :=
  { sensitivityModel with superposedState := true }

def changedDeviceModel :=
  { sensitivityModel with device := true }

def changedReadyMachineStateModel :=
  { sensitivityModel with readyMachineState := true }

def changedLinearOutputModel :=
  { sensitivityModel with linearOutput := true }

def changedRegimeModel :=
  { sensitivityModel with regime := true }

def changedCloneOutputModel :=
  { sensitivityModel with cloneOutput := fun _ => true }

def changedValidityModel :=
  { sensitivityModel with validAt := fun _ _ => True }

def changedStateOfModel :=
  { sensitivityModel with stateOfAt := fun _ _ _ => True }

def changedStatesDistinctModel :=
  { sensitivityModel with statesDistinctAt := fun _ _ _ => True }

def changedSuperpositionModel :=
  { sensitivityModel with
      nontrivialSuperpositionAt := fun _ _ _ _ => True }

def changedDeviceReadyModel :=
  { sensitivityModel with deviceReadyAt := fun _ _ _ => True }

def changedLinearEvolutionModel :=
  { sensitivityModel with linearEvolutionAt := fun _ _ => True }

def changedEvolvesToModel :=
  { sensitivityModel with evolvesToAt := fun _ _ _ _ _ => True }

def changedCopiesStateModel :=
  { sensitivityModel with copiesStateAt := fun _ _ _ => True }

theorem selected_linear_replication_indices_are_distinct :
    sensitivityContext.SelectedLinearReplicationSemanticsAt
        sensitivityModel ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedDescriptionModel) ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedSystemModel) ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedFirstBasisStateModel) ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedSecondBasisStateModel) ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedSuperposedStateModel) ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedDeviceModel) ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedReadyMachineStateModel) ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedLinearOutputModel) ∧
      ¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro equal
  · unfold SelectedLinearReplicationSemanticsAt at equal
    have changed := congrArg (fun model => model.description) equal
    simp [changedDescriptionModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · unfold SelectedLinearReplicationSemanticsAt at equal
    have changed := congrArg (fun model => model.system) equal
    simp [changedSystemModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · unfold SelectedLinearReplicationSemanticsAt at equal
    have changed := congrArg (fun model => model.firstBasisState) equal
    simp [changedFirstBasisStateModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · unfold SelectedLinearReplicationSemanticsAt at equal
    have changed := congrArg (fun model => model.secondBasisState) equal
    simp [changedSecondBasisStateModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · unfold SelectedLinearReplicationSemanticsAt at equal
    have changed := congrArg (fun model => model.superposedState) equal
    simp [changedSuperposedStateModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · unfold SelectedLinearReplicationSemanticsAt at equal
    have changed := congrArg (fun model => model.device) equal
    simp [changedDeviceModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · unfold SelectedLinearReplicationSemanticsAt at equal
    have changed := congrArg (fun model => model.readyMachineState) equal
    simp [changedReadyMachineStateModel, sensitivityModel,
      sensitivityContext, selectedModel, modelAt] at changed
  · unfold SelectedLinearReplicationSemanticsAt at equal
    have changed := congrArg (fun model => model.linearOutput) equal
    simp [changedLinearOutputModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · unfold SelectedLinearReplicationSemanticsAt at equal
    have changed := congrArg (fun model => model.regime) equal
    simp [changedRegimeModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed

theorem selected_linear_replication_functions_are_not_semantically_inert :
    (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedCloneOutputModel) ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedValidityModel) ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedStateOfModel) ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedStatesDistinctModel) ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedSuperpositionModel) ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedDeviceReadyModel) ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedLinearEvolutionModel) ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedEvolvesToModel) ∧
      ¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedCopiesStateModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    unfold SelectedLinearReplicationSemanticsAt at selected
    have changed := congrArg (fun model => model.cloneOutput false) selected
    simp [changedCloneOutputModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedLinearReplicationSemanticsAt at selected
    have changed := congrArg (fun model => model.validAt false false) selected
    simp [changedValidityModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedLinearReplicationSemanticsAt at selected
    have changed :=
      congrArg (fun model => model.stateOfAt false false false) selected
    simp [changedStateOfModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedLinearReplicationSemanticsAt at selected
    have changed :=
      congrArg (fun model => model.statesDistinctAt false false false)
        selected
    simp [changedStatesDistinctModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedLinearReplicationSemanticsAt at selected
    have changed :=
      congrArg
        (fun model =>
          model.nontrivialSuperpositionAt false false false false)
        selected
    simp [changedSuperpositionModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedLinearReplicationSemanticsAt at selected
    have changed :=
      congrArg (fun model => model.deviceReadyAt false false false) selected
    simp [changedDeviceReadyModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedLinearReplicationSemanticsAt at selected
    have changed :=
      congrArg (fun model => model.linearEvolutionAt false false) selected
    simp [changedLinearEvolutionModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedLinearReplicationSemanticsAt at selected
    have changed :=
      congrArg (fun model => model.evolvesToAt false false false false false)
        selected
    simp [changedEvolvesToModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedLinearReplicationSemanticsAt at selected
    have changed :=
      congrArg (fun model => model.copiesStateAt false false false) selected
    simp [changedCopiesStateModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed

theorem selected_linear_replication_components_are_not_semantically_inert :
    (sensitivityContext.SelectedLinearReplicationSemanticsAt
        sensitivityModel ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedDescriptionModel) ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedSystemModel) ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedFirstBasisStateModel) ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedSecondBasisStateModel) ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedSuperposedStateModel) ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedDeviceModel) ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedReadyMachineStateModel) ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedLinearOutputModel) ∧
      ¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedRegimeModel) ∧
    ((¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedCloneOutputModel) ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedValidityModel) ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedStateOfModel) ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedStatesDistinctModel) ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedSuperpositionModel) ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedDeviceReadyModel) ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedLinearEvolutionModel) ∧
      (¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedEvolvesToModel) ∧
      ¬sensitivityContext.SelectedLinearReplicationSemanticsAt
        changedCopiesStateModel) :=
  ⟨selected_linear_replication_indices_are_distinct,
    selected_linear_replication_functions_are_not_semantically_inert⟩

inductive PhysicalReplicationDescription where
  | polarizationAnalysis
  | nonorthogonalAnalysis
  | singletSpinMultiplierAnalysis
deriving DecidableEq, Repr

inductive PhysicalReplicationSystem where
  | polarizationPhoton
  | nonorthogonalPhoton
  | singletSpinElectron
deriving DecidableEq, Repr

inductive PhysicalReplicationState where
  | vertical
  | horizontal
  | polarizedSuperposition
  | firstNonorthogonal
  | secondNonorthogonal
  | nonorthogonalSuperposition
  | xSpinPlus
  | xSpinMinus
  | zSpinPlus
deriving DecidableEq, Repr

inductive PhysicalReplicationDevice where
  | polarizationDuplicator
  | nonorthogonalDuplicator
  | spinBurstMultiplier
deriving DecidableEq, Repr

inductive PhysicalReplicationMachine where
  | polarizationReady
  | nonorthogonalReady
  | spinMultiplierReady
deriving DecidableEq, Repr

inductive PhysicalReplicationOutput where
  | verticalClone
  | horizontalClone
  | requiredPolarizationClone
  | linearPolarizationOutput
  | firstNonorthogonalClone
  | secondNonorthogonalClone
  | requiredNonorthogonalClone
  | linearNonorthogonalOutput
  | allPlusSpinBurst
  | allMinusSpinBurst
  | requiredZSpinCloneBurst
  | linearZSpinBranchBurst
deriving DecidableEq, Repr

inductive PhysicalReplicationRegime where
  | polarizationUnitary
  | nonorthogonalUnitary
  | singletSpinMultiplierUnitary
deriving DecidableEq, Repr

def physicalReplicationCloneOutput :
    PhysicalReplicationState → PhysicalReplicationOutput
  | .vertical => .verticalClone
  | .horizontal => .horizontalClone
  | .polarizedSuperposition => .requiredPolarizationClone
  | .firstNonorthogonal => .firstNonorthogonalClone
  | .secondNonorthogonal => .secondNonorthogonalClone
  | .nonorthogonalSuperposition => .requiredNonorthogonalClone
  | .xSpinPlus => .allPlusSpinBurst
  | .xSpinMinus => .allMinusSpinBurst
  | .zSpinPlus => .requiredZSpinCloneBurst

def physicalPolarizationReplicationContext :
    LinearStateReplicationContext
      PhysicalReplicationDescription PhysicalReplicationSystem
        PhysicalReplicationState PhysicalReplicationDevice
          PhysicalReplicationMachine PhysicalReplicationOutput
            PhysicalReplicationRegime where
  selectedDescription := .polarizationAnalysis
  selectedSystem := .polarizationPhoton
  selectedFirstBasisState := .vertical
  selectedSecondBasisState := .horizontal
  selectedSuperposedState := .polarizedSuperposition
  selectedDevice := .polarizationDuplicator
  selectedReadyMachineState := .polarizationReady
  selectedLinearOutput := .linearPolarizationOutput
  selectedRegime := .polarizationUnitary
  validity.validAt
    | .polarizationAnalysis, .polarizationUnitary => True
    | .nonorthogonalAnalysis, .nonorthogonalUnitary => True
    | .singletSpinMultiplierAnalysis,
        .singletSpinMultiplierUnitary => True
    | _, _ => False
  cloneOutput := physicalReplicationCloneOutput
  stateOfAt
    | .vertical, .polarizationPhoton, .polarizationUnitary => True
    | .horizontal, .polarizationPhoton, .polarizationUnitary => True
    | .polarizedSuperposition, .polarizationPhoton,
        .polarizationUnitary => True
    | .firstNonorthogonal, .nonorthogonalPhoton,
        .nonorthogonalUnitary => True
    | .secondNonorthogonal, .nonorthogonalPhoton,
        .nonorthogonalUnitary => True
    | .nonorthogonalSuperposition, .nonorthogonalPhoton,
        .nonorthogonalUnitary => True
    | .xSpinPlus, .singletSpinElectron,
        .singletSpinMultiplierUnitary => True
    | .xSpinMinus, .singletSpinElectron,
        .singletSpinMultiplierUnitary => True
    | .zSpinPlus, .singletSpinElectron,
        .singletSpinMultiplierUnitary => True
    | _, _, _ => False
  statesDistinctAt
    | .vertical, .horizontal, .polarizationUnitary => True
    | .firstNonorthogonal, .secondNonorthogonal,
        .nonorthogonalUnitary => True
    | .xSpinPlus, .xSpinMinus,
        .singletSpinMultiplierUnitary => True
    | _, _, _ => False
  nontrivialSuperpositionAt
    | .polarizedSuperposition, .vertical, .horizontal,
        .polarizationUnitary => True
    | .nonorthogonalSuperposition, .firstNonorthogonal,
        .secondNonorthogonal, .nonorthogonalUnitary => True
    | .zSpinPlus, .xSpinPlus, .xSpinMinus,
        .singletSpinMultiplierUnitary => True
    | _, _, _, _ => False
  deviceReadyAt
    | .polarizationDuplicator, .polarizationReady,
        .polarizationUnitary => True
    | .nonorthogonalDuplicator, .nonorthogonalReady,
        .nonorthogonalUnitary => True
    | .spinBurstMultiplier, .spinMultiplierReady,
        .singletSpinMultiplierUnitary => True
    | _, _, _ => False
  linearEvolutionAt
    | .polarizationDuplicator, .polarizationUnitary => True
    | .nonorthogonalDuplicator, .nonorthogonalUnitary => True
    | .spinBurstMultiplier, .singletSpinMultiplierUnitary => True
    | _, _ => False
  evolvesToAt
    | .polarizationDuplicator, .vertical, .polarizationReady,
        .verticalClone, .polarizationUnitary => True
    | .polarizationDuplicator, .horizontal, .polarizationReady,
        .horizontalClone, .polarizationUnitary => True
    | .polarizationDuplicator, .polarizedSuperposition, .polarizationReady,
        .linearPolarizationOutput, .polarizationUnitary => True
    | .nonorthogonalDuplicator, .firstNonorthogonal, .nonorthogonalReady,
        .firstNonorthogonalClone, .nonorthogonalUnitary => True
    | .nonorthogonalDuplicator, .secondNonorthogonal, .nonorthogonalReady,
        .secondNonorthogonalClone, .nonorthogonalUnitary => True
    | .nonorthogonalDuplicator, .nonorthogonalSuperposition,
        .nonorthogonalReady, .linearNonorthogonalOutput,
        .nonorthogonalUnitary => True
    | .spinBurstMultiplier, .xSpinPlus, .spinMultiplierReady,
        .allPlusSpinBurst, .singletSpinMultiplierUnitary => True
    | .spinBurstMultiplier, .xSpinMinus, .spinMultiplierReady,
        .allMinusSpinBurst, .singletSpinMultiplierUnitary => True
    | .spinBurstMultiplier, .zSpinPlus, .spinMultiplierReady,
        .linearZSpinBranchBurst, .singletSpinMultiplierUnitary => True
    | _, _, _, _, _ => False
  copiesStateAt :=
    fun output state _ => output = physicalReplicationCloneOutput state

def physicalPolarizationReplicationModel :=
  physicalPolarizationReplicationContext.selectedModel

def physicalBasisReplicationOnlyContext :
    LinearStateReplicationContext
      PhysicalReplicationDescription PhysicalReplicationSystem
        PhysicalReplicationState PhysicalReplicationDevice
          PhysicalReplicationMachine PhysicalReplicationOutput
            PhysicalReplicationRegime :=
  { physicalPolarizationReplicationContext with
      evolvesToAt
        | .polarizationDuplicator, .vertical, .polarizationReady,
            .verticalClone, .polarizationUnitary => True
        | .polarizationDuplicator, .horizontal, .polarizationReady,
            .horizontalClone, .polarizationUnitary => True
        | .nonorthogonalDuplicator, .firstNonorthogonal, .nonorthogonalReady,
            .firstNonorthogonalClone, .nonorthogonalUnitary => True
        | .nonorthogonalDuplicator, .secondNonorthogonal, .nonorthogonalReady,
            .secondNonorthogonalClone, .nonorthogonalUnitary => True
        | .nonorthogonalDuplicator, .nonorthogonalSuperposition,
            .nonorthogonalReady, .linearNonorthogonalOutput,
            .nonorthogonalUnitary => True
        | _, _, _, _, _ => False }

def physicalBasisReplicationOnlyModel :=
  physicalBasisReplicationOnlyContext.selectedModel

def physicalNondeterministicReplicationContext :
    LinearStateReplicationContext
      PhysicalReplicationDescription PhysicalReplicationSystem
        PhysicalReplicationState PhysicalReplicationDevice
          PhysicalReplicationMachine PhysicalReplicationOutput
            PhysicalReplicationRegime :=
  { physicalPolarizationReplicationContext with
      evolvesToAt
        | .polarizationDuplicator, .vertical, .polarizationReady,
            .verticalClone, .polarizationUnitary => True
        | .polarizationDuplicator, .horizontal, .polarizationReady,
            .horizontalClone, .polarizationUnitary => True
        | .polarizationDuplicator, .polarizedSuperposition, .polarizationReady,
            .linearPolarizationOutput, .polarizationUnitary => True
        | .polarizationDuplicator, .polarizedSuperposition, .polarizationReady,
            .requiredPolarizationClone, .polarizationUnitary => True
        | .nonorthogonalDuplicator, .firstNonorthogonal, .nonorthogonalReady,
            .firstNonorthogonalClone, .nonorthogonalUnitary => True
        | .nonorthogonalDuplicator, .secondNonorthogonal, .nonorthogonalReady,
            .secondNonorthogonalClone, .nonorthogonalUnitary => True
        | .nonorthogonalDuplicator, .nonorthogonalSuperposition,
            .nonorthogonalReady, .linearNonorthogonalOutput,
            .nonorthogonalUnitary => True
        | _, _, _, _, _ => False }

def physicalNondeterministicReplicationModel :=
  physicalNondeterministicReplicationContext.selectedModel

def nonorthogonalReplicationControlContext :
    LinearStateReplicationContext
      PhysicalReplicationDescription PhysicalReplicationSystem
        PhysicalReplicationState PhysicalReplicationDevice
          PhysicalReplicationMachine PhysicalReplicationOutput
            PhysicalReplicationRegime :=
  { physicalPolarizationReplicationContext with
      selectedDescription := .nonorthogonalAnalysis
      selectedSystem := .nonorthogonalPhoton
      selectedFirstBasisState := .firstNonorthogonal
      selectedSecondBasisState := .secondNonorthogonal
      selectedSuperposedState := .nonorthogonalSuperposition
      selectedDevice := .nonorthogonalDuplicator
      selectedReadyMachineState := .nonorthogonalReady
      selectedLinearOutput := .linearNonorthogonalOutput
      selectedRegime := .nonorthogonalUnitary }

def nonorthogonalReplicationControlModel :=
  nonorthogonalReplicationControlContext.selectedModel

def physicalDieksSpinReplicationContext :
    LinearStateReplicationContext
      PhysicalReplicationDescription PhysicalReplicationSystem
        PhysicalReplicationState PhysicalReplicationDevice
          PhysicalReplicationMachine PhysicalReplicationOutput
            PhysicalReplicationRegime :=
  { physicalPolarizationReplicationContext with
      selectedDescription := .singletSpinMultiplierAnalysis
      selectedSystem := .singletSpinElectron
      selectedFirstBasisState := .xSpinPlus
      selectedSecondBasisState := .xSpinMinus
      selectedSuperposedState := .zSpinPlus
      selectedDevice := .spinBurstMultiplier
      selectedReadyMachineState := .spinMultiplierReady
      selectedLinearOutput := .linearZSpinBranchBurst
      selectedRegime := .singletSpinMultiplierUnitary }

def physicalDieksSpinReplicationModel :=
  physicalDieksSpinReplicationContext.selectedModel

theorem
    quantum_no_cloning_distinguishes_basis_superposition_outputs_devices_and_controls :
    physicalPolarizationReplicationModel.firstBasisState ≠
        physicalPolarizationReplicationModel.secondBasisState ∧
      physicalPolarizationReplicationModel.superposedState ≠
          physicalPolarizationReplicationModel.firstBasisState ∧
        physicalPolarizationReplicationModel.linearOutput ≠
            physicalPolarizationReplicationModel.cloneOutput
              .polarizedSuperposition ∧
          physicalPolarizationReplicationModel.device ≠
              nonorthogonalReplicationControlModel.device ∧
            physicalBasisReplicationOnlyModel.SelectedReplicationSetup ∧
              ¬physicalBasisReplicationOnlyModel.evolvesToAt
                  .polarizationDuplicator .polarizedSuperposition
                    .polarizationReady .linearPolarizationOutput
                      .polarizationUnitary ∧
                physicalNondeterministicReplicationModel.evolvesToAt
                    .polarizationDuplicator .polarizedSuperposition
                      .polarizationReady .linearPolarizationOutput
                        .polarizationUnitary ∧
                  physicalNondeterministicReplicationModel.evolvesToAt
                      .polarizationDuplicator .polarizedSuperposition
                        .polarizationReady .requiredPolarizationClone
                          .polarizationUnitary ∧
                    ¬physicalNondeterministicReplicationModel.SelectedEvolutionOutputUnique ∧
                      physicalPolarizationReplicationContext.EstablishedLinearStateReplicationObstructionAt
                          physicalPolarizationReplicationModel ∧
                        nonorthogonalReplicationControlContext.EstablishedLinearStateReplicationObstructionAt
                            nonorthogonalReplicationControlModel := by
  have polarizationUnique :
      physicalPolarizationReplicationModel.SelectedEvolutionOutputUnique := by
    intro first second firstEvolution secondEvolution
    have firstIsLinear : first = .linearPolarizationOutput := by
      cases first <;>
        simp [physicalPolarizationReplicationModel,
          physicalPolarizationReplicationContext, selectedModel, modelAt]
            at firstEvolution ⊢
    have secondIsLinear : second = .linearPolarizationOutput := by
      cases second <;>
        simp [physicalPolarizationReplicationModel,
          physicalPolarizationReplicationContext, selectedModel, modelAt]
            at secondEvolution ⊢
    exact firstIsLinear.trans secondIsLinear.symm
  have controlUnique :
      nonorthogonalReplicationControlModel.SelectedEvolutionOutputUnique := by
    intro first second firstEvolution secondEvolution
    have firstIsLinear : first = .linearNonorthogonalOutput := by
      cases first <;>
        simp [nonorthogonalReplicationControlModel,
          nonorthogonalReplicationControlContext,
          physicalPolarizationReplicationContext, selectedModel, modelAt]
            at firstEvolution ⊢
    have secondIsLinear : second = .linearNonorthogonalOutput := by
      cases second <;>
        simp [nonorthogonalReplicationControlModel,
          nonorthogonalReplicationControlContext,
          physicalPolarizationReplicationContext, selectedModel, modelAt]
            at secondEvolution ⊢
    exact firstIsLinear.trans secondIsLinear.symm
  have noNondeterministicUniqueness :
      ¬physicalNondeterministicReplicationModel.SelectedEvolutionOutputUnique := by
    intro unique
    have incompatible :=
      unique .linearPolarizationOutput .requiredPolarizationClone
        trivial trivial
    cases incompatible
  have noPolarizationReplicator :
      ¬physicalPolarizationReplicationModel.ArbitraryStateReplicator := by
    intro replicator
    have copied := replicator .polarizedSuperposition trivial
    simp [physicalPolarizationReplicationModel,
      physicalPolarizationReplicationContext,
      physicalReplicationCloneOutput, selectedModel, modelAt] at copied
  have noNonorthogonalReplicator :
      ¬nonorthogonalReplicationControlModel.ArbitraryStateReplicator := by
    intro replicator
    have copied := replicator .nonorthogonalSuperposition trivial
    simp [nonorthogonalReplicationControlModel,
      nonorthogonalReplicationControlContext,
      physicalPolarizationReplicationContext,
      physicalReplicationCloneOutput, selectedModel, modelAt] at copied
  have polarizationEstablished :
      physicalPolarizationReplicationContext.EstablishedLinearStateReplicationObstructionAt
          physicalPolarizationReplicationModel := by
    refine ⟨rfl, ?_⟩
    refine ⟨?_, polarizationUnique, trivial, by decide,
      noPolarizationReplicator⟩
    simp [LinearStateReplicationModel.SelectedReplicationSetup,
      LinearStateReplicationModel.PairwiseDistinctSelectedStates,
      LinearStateReplicationModel.ReplicatesSelectedStateAt,
      physicalPolarizationReplicationModel,
      physicalPolarizationReplicationContext,
      physicalReplicationCloneOutput, selectedModel, modelAt]
  have controlEstablished :
      nonorthogonalReplicationControlContext.EstablishedLinearStateReplicationObstructionAt
          nonorthogonalReplicationControlModel := by
    refine ⟨rfl, ?_⟩
    refine ⟨?_, controlUnique, trivial, by decide,
      noNonorthogonalReplicator⟩
    simp [LinearStateReplicationModel.SelectedReplicationSetup,
      LinearStateReplicationModel.PairwiseDistinctSelectedStates,
      LinearStateReplicationModel.ReplicatesSelectedStateAt,
      nonorthogonalReplicationControlModel,
      nonorthogonalReplicationControlContext,
      physicalPolarizationReplicationContext,
      physicalReplicationCloneOutput, selectedModel, modelAt]
  refine ⟨by decide, by decide, by decide, by decide, ?_,
    ?_, trivial, trivial, noNondeterministicUniqueness,
    polarizationEstablished, controlEstablished⟩
  · simp [LinearStateReplicationModel.SelectedReplicationSetup,
      LinearStateReplicationModel.PairwiseDistinctSelectedStates,
      LinearStateReplicationModel.ReplicatesSelectedStateAt,
      physicalBasisReplicationOnlyModel, physicalBasisReplicationOnlyContext,
      physicalPolarizationReplicationContext,
      physicalReplicationCloneOutput, selectedModel, modelAt]
  · simp [physicalBasisReplicationOnlyModel,
      physicalBasisReplicationOnlyContext,
      physicalPolarizationReplicationContext, selectedModel, modelAt]

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalNoCloningSource where
  | woottersZurek1982
  | dieks1982
deriving DecidableEq, Repr

inductive PhysicalNoCloningDerivation where
  | photonPolarizationApparatusAndTensorSquare
  | singletSpinMultiplierAndOccupationStatistics
deriving DecidableEq, Repr

inductive PhysicalNoCloningSourceBranch where
  | woottersNormalizedPolarizationBasis
  | woottersEqualApparatusLinearOutput
  | woottersDistinctApparatusMixedOutput
  | woottersRequiredTensorSquareCrossTerms
  | woottersStimulatedAndSpontaneousEmission
  | woottersSelectedBasisAndSignallingScope
  | dieksSingletAndDistinctMeasurementChoices
  | dieksCommutingRepeatedMeasurementRoute
  | dieksSpinSuperpositionAndBranchLinearity
  | dieksHalfSplitOrthogonalityAndBornStatistics
  | dieksConditionalNaiveMultiplierPrediction
  | dieksSameDistributionAndSingleRunNoSignal
deriving DecidableEq, Repr

inductive PhysicalNoCloningScopeClaim where
  | woottersArbitraryPolarizationAmplificationExcluded
  | woottersSelectedOrthogonalPolarizationsRemainCopyable
  | woottersEqualStimulatedAndRandomSpontaneousNoise
  | dieksRepeatedMeasurementNoSignalling
  | dieksSingleRunNoSignallingFromLinearStatistics
  | stimulatedEmissionExperimentMayEventuallyReportResults
  | copyingTwoBasisStatesImpliesUniversalCloning
  | distinctApparatusRecordsLeavePurePhotonOutput
  | requiredTensorSquareContainsNoMixedPolarizationTerms
  | spontaneousPhotonAlwaysCopiesInputPolarization
  | stimulatedEmissionExperimentAlreadyCompleted
  | commutativityAloneSettlesNonlinearSingleRunMultiplier
  | naiveHalfSplitActuallyOccursInLinearBurst
  | identicalRemoteDistributionsTransmitMessage
  | noCloningAloneProvesEveryNoSignallingTheorem
deriving DecidableEq, Repr

/-- Physical photon and spin-multiplier values without embedded conclusions. -/
structure PhysicalNoCloningSourceReadout where
  source : PhysicalNoCloningSource
  derivation : PhysicalNoCloningDerivation
  branch : PhysicalNoCloningSourceBranch
  model :
    LinearStateReplicationModel
      PhysicalReplicationDescription PhysicalReplicationSystem
        PhysicalReplicationState PhysicalReplicationDevice
          PhysicalReplicationMachine PhysicalReplicationOutput
            PhysicalReplicationRegime
  verticalAmplitudeValue : Real
  horizontalAmplitudeValue : Real
  fortyFiveDegreeAmplitudeValue : Real
  linearVerticalVerticalAmplitudeValue : Real
  linearVerticalHorizontalAmplitudeValue : Real
  linearHorizontalVerticalAmplitudeValue : Real
  linearHorizontalHorizontalAmplitudeValue : Real
  cloneVerticalVerticalAmplitudeValue : Real
  cloneVerticalHorizontalAmplitudeValue : Real
  cloneHorizontalVerticalAmplitudeValue : Real
  cloneHorizontalHorizontalAmplitudeValue : Real
  apparatusVerticalRecordValue : Nat
  apparatusHorizontalRecordValue : Nat
  reducedPhotonPurityValue : Real
  copiedBasisStateCountValue : Nat
  stimulatedEmissionProbabilityValue : Real
  spontaneousEmissionProbabilityValue : Real
  randomSpontaneousVerticalProbabilityValue : Real
  randomSpontaneousHorizontalProbabilityValue : Real
  totalSingletSpinValue : Nat
  xBasisInnerProductValue : Real
  burstParticleCountValue : Nat
  allPlusOccupationValue : Nat
  allPlusOppositeOccupationValue : Nat
  allMinusOccupationValue : Nat
  allMinusOppositeOccupationValue : Nat
  halfSplitOccupationValue : Nat
  halfSplitOppositeOccupationValue : Nat
  allPlusMachineRecordValue : Nat
  allMinusMachineRecordValue : Nat
  selectedZRelativeSignValue : Real
  zInputPlusAmplitudeValue : Real
  zInputMinusAmplitudeValue : Real
  plusBranchAmplitudeValue : Real
  minusBranchAmplitudeValue : Real
  halfSplitAmplitudeValue : Real
  actualAllPlusSectorAmplitudeValue : Real
  actualAllMinusSectorAmplitudeValue : Real
  actualHalfSplitSectorAmplitudeValue : Real
  jointBranchCoherenceValue : Real
  allPlusProbabilityValue : Real
  allMinusProbabilityValue : Real
  halfSplitProbabilityValue : Real
  naiveHalfSplitMultiplicityValue : Nat
  naiveSingleSpinProbabilityValue : Real
  naiveHalfSplitProbabilityValue : Real
  repeatedXChoiceExpectationValue : Real
  repeatedZChoiceExpectationValue : Real
  xChoiceAllPlusProbabilityValue : Real
  zChoiceAllPlusProbabilityValue : Real
  xChoiceAllMinusProbabilityValue : Real
  zChoiceAllMinusProbabilityValue : Real
  apparatusRecordsDistinguishable : Bool
  selectedBasisCopyingAllowed : Bool
  linearOutputDeterministic : Bool
  universalCloningEstablished : Bool
  spontaneousPolarizationIndependent : Bool
  stimulatedReplicationExperimentUnderway : Bool
  stimulatedReplicationExperimentCompleted : Bool
  perfectStimulatedAmplifierEstablished : Bool
  conditionalEprSignalRequiresImpossibleClone : Bool
  actualSuperluminalSignalEstablished : Bool
  generalizationToLinearQuantumSystemsRetained : Bool
  noCloningAloneProvesEveryNoSignallingTheorem : Bool
  spacelikeSeparationRetained : Bool
  xAndZMeasurementChoicesDistinct : Bool
  spacelikeMeasurementOperatorsCommute : Bool
  repeatedExperimentSignalEstablished : Bool
  coherentMultiplierBranchRetained : Bool
  halfSplitOrthogonalityRetained : Bool
  naiveUniversalMultiplierPhysicallyRealizable : Bool
  naiveConditionalSignalRetained : Bool
  singleRunMessageEstablished : Bool
  linearityEssentialForSingleRunCausalProtection : Bool
  commutativityAloneSettlesSingleRunMultiplier : Bool

def PhysicalWoottersNormalizedPolarizationBasisAt
    (readout : PhysicalNoCloningSourceReadout) : Prop :=
  readout.source = .woottersZurek1982 ∧
    readout.derivation = .photonPolarizationApparatusAndTensorSquare ∧
      readout.branch = .woottersNormalizedPolarizationBasis ∧
        readout.model = physicalPolarizationReplicationModel ∧
          0 < readout.verticalAmplitudeValue ∧
            0 < readout.horizontalAmplitudeValue ∧
              readout.verticalAmplitudeValue ^ 2 +
                  readout.horizontalAmplitudeValue ^ 2 = 1 ∧
                readout.fortyFiveDegreeAmplitudeValue = Real.sqrt 2 / 2 ∧
                  readout.fortyFiveDegreeAmplitudeValue ^ 2 = 1 / 2 ∧
                    readout.copiedBasisStateCountValue = 2 ∧
                      readout.selectedBasisCopyingAllowed = true

def PhysicalWoottersEqualApparatusLinearOutputAt
    (readout : PhysicalNoCloningSourceReadout) : Prop :=
  readout.source = .woottersZurek1982 ∧
    readout.derivation = .photonPolarizationApparatusAndTensorSquare ∧
      readout.branch = .woottersEqualApparatusLinearOutput ∧
        readout.model = physicalPolarizationReplicationModel ∧
          readout.apparatusVerticalRecordValue =
              readout.apparatusHorizontalRecordValue ∧
            readout.linearVerticalVerticalAmplitudeValue =
                readout.verticalAmplitudeValue ∧
              readout.linearVerticalHorizontalAmplitudeValue = 0 ∧
                readout.linearHorizontalVerticalAmplitudeValue = 0 ∧
                  readout.linearHorizontalHorizontalAmplitudeValue =
                      readout.horizontalAmplitudeValue ∧
                    readout.reducedPhotonPurityValue = 1 ∧
                      readout.linearOutputDeterministic = true

def PhysicalWoottersDistinctApparatusMixedOutputAt
    (readout : PhysicalNoCloningSourceReadout) : Prop :=
  readout.source = .woottersZurek1982 ∧
    readout.derivation = .photonPolarizationApparatusAndTensorSquare ∧
      readout.branch = .woottersDistinctApparatusMixedOutput ∧
        readout.model = physicalPolarizationReplicationModel ∧
          readout.apparatusVerticalRecordValue ≠
              readout.apparatusHorizontalRecordValue ∧
            readout.apparatusRecordsDistinguishable = true ∧
              readout.reducedPhotonPurityValue =
                  (readout.verticalAmplitudeValue ^ 2) ^ 2 +
                    (readout.horizontalAmplitudeValue ^ 2) ^ 2 ∧
                0 < readout.reducedPhotonPurityValue ∧
                  readout.reducedPhotonPurityValue < 1

def PhysicalWoottersRequiredTensorSquareCrossTermsAt
    (readout : PhysicalNoCloningSourceReadout) : Prop :=
  readout.source = .woottersZurek1982 ∧
    readout.derivation = .photonPolarizationApparatusAndTensorSquare ∧
      readout.branch = .woottersRequiredTensorSquareCrossTerms ∧
        readout.model = physicalPolarizationReplicationModel ∧
          readout.cloneVerticalVerticalAmplitudeValue =
              readout.verticalAmplitudeValue ^ 2 ∧
            readout.cloneVerticalHorizontalAmplitudeValue =
                readout.verticalAmplitudeValue *
                  readout.horizontalAmplitudeValue ∧
              readout.cloneHorizontalVerticalAmplitudeValue =
                  readout.verticalAmplitudeValue *
                    readout.horizontalAmplitudeValue ∧
                readout.cloneHorizontalHorizontalAmplitudeValue =
                    readout.horizontalAmplitudeValue ^ 2 ∧
                  readout.linearVerticalHorizontalAmplitudeValue = 0 ∧
                    0 < readout.cloneVerticalHorizontalAmplitudeValue ∧
                      readout.universalCloningEstablished = false

def PhysicalWoottersStimulatedAndSpontaneousEmissionAt
    (readout : PhysicalNoCloningSourceReadout) : Prop :=
  readout.source = .woottersZurek1982 ∧
    readout.derivation = .photonPolarizationApparatusAndTensorSquare ∧
      readout.branch = .woottersStimulatedAndSpontaneousEmission ∧
        readout.model = physicalPolarizationReplicationModel ∧
          readout.stimulatedEmissionProbabilityValue = 1 / 2 ∧
            readout.spontaneousEmissionProbabilityValue = 1 / 2 ∧
              readout.stimulatedEmissionProbabilityValue =
                  readout.spontaneousEmissionProbabilityValue ∧
                readout.randomSpontaneousVerticalProbabilityValue = 1 / 2 ∧
                  readout.randomSpontaneousHorizontalProbabilityValue = 1 / 2 ∧
                    readout.spontaneousPolarizationIndependent = true ∧
                      readout.stimulatedReplicationExperimentUnderway = true ∧
                        readout.stimulatedReplicationExperimentCompleted = false ∧
                          readout.perfectStimulatedAmplifierEstablished = false

def PhysicalWoottersSelectedBasisAndSignallingScopeAt
    (readout : PhysicalNoCloningSourceReadout) : Prop :=
  readout.source = .woottersZurek1982 ∧
    readout.derivation = .photonPolarizationApparatusAndTensorSquare ∧
      readout.branch = .woottersSelectedBasisAndSignallingScope ∧
        readout.model = physicalPolarizationReplicationModel ∧
          readout.selectedBasisCopyingAllowed = true ∧
            readout.universalCloningEstablished = false ∧
              readout.conditionalEprSignalRequiresImpossibleClone = true ∧
                readout.actualSuperluminalSignalEstablished = false ∧
                  readout.generalizationToLinearQuantumSystemsRetained = true ∧
                    readout.noCloningAloneProvesEveryNoSignallingTheorem = false

def PhysicalDieksSingletAndDistinctMeasurementChoicesAt
    (readout : PhysicalNoCloningSourceReadout) : Prop :=
  readout.source = .dieks1982 ∧
    readout.derivation = .singletSpinMultiplierAndOccupationStatistics ∧
      readout.branch = .dieksSingletAndDistinctMeasurementChoices ∧
        readout.model = physicalDieksSpinReplicationModel ∧
          readout.totalSingletSpinValue = 0 ∧
            readout.xBasisInnerProductValue = 0 ∧
              readout.spacelikeSeparationRetained = true ∧
                readout.xAndZMeasurementChoicesDistinct = true ∧
                  readout.copiedBasisStateCountValue = 2

def PhysicalDieksCommutingRepeatedMeasurementRouteAt
    (readout : PhysicalNoCloningSourceReadout) : Prop :=
  readout.source = .dieks1982 ∧
    readout.derivation = .singletSpinMultiplierAndOccupationStatistics ∧
      readout.branch = .dieksCommutingRepeatedMeasurementRoute ∧
        readout.model = physicalDieksSpinReplicationModel ∧
          readout.spacelikeMeasurementOperatorsCommute = true ∧
            readout.repeatedXChoiceExpectationValue =
                readout.repeatedZChoiceExpectationValue ∧
              readout.repeatedExperimentSignalEstablished = false ∧
                readout.commutativityAloneSettlesSingleRunMultiplier = false

def PhysicalDieksJointMultiplierStateAt
    (readout : PhysicalNoCloningSourceReadout) : Prop :=
  readout.actualAllPlusSectorAmplitudeValue =
      readout.plusBranchAmplitudeValue ∧
    readout.actualAllMinusSectorAmplitudeValue =
        readout.minusBranchAmplitudeValue ∧
      readout.actualHalfSplitSectorAmplitudeValue =
          readout.halfSplitAmplitudeValue ∧
        readout.jointBranchCoherenceValue =
          readout.actualAllPlusSectorAmplitudeValue *
            readout.actualAllMinusSectorAmplitudeValue

def PhysicalDieksOccupationSectorSeparationAt
    (readout : PhysicalNoCloningSourceReadout) : Prop :=
  (readout.halfSplitOccupationValue ≠
        readout.allPlusOccupationValue ∨
      readout.halfSplitOppositeOccupationValue ≠
        readout.allPlusOppositeOccupationValue) ∧
    (readout.halfSplitOccupationValue ≠
        readout.allMinusOppositeOccupationValue ∨
      readout.halfSplitOppositeOccupationValue ≠
        readout.allMinusOccupationValue)

def PhysicalDieksCoherenceReportAccurateAt
    (readout : PhysicalNoCloningSourceReadout) : Prop :=
  (readout.coherentMultiplierBranchRetained = true) ↔
    PhysicalDieksJointMultiplierStateAt readout

def PhysicalDieksOrthogonalityReportAccurateAt
    (readout : PhysicalNoCloningSourceReadout) : Prop :=
  (readout.halfSplitOrthogonalityRetained = true) ↔
    PhysicalDieksOccupationSectorSeparationAt readout

def PhysicalDieksSpinSuperpositionAndBranchLinearityAt
    (readout : PhysicalNoCloningSourceReadout) : Prop :=
  readout.source = .dieks1982 ∧
    readout.derivation = .singletSpinMultiplierAndOccupationStatistics ∧
      readout.branch = .dieksSpinSuperpositionAndBranchLinearity ∧
        readout.model = physicalDieksSpinReplicationModel ∧
          (readout.selectedZRelativeSignValue = 1 ∨
            readout.selectedZRelativeSignValue = -1) ∧
            readout.zInputPlusAmplitudeValue = Real.sqrt 2 / 2 ∧
              readout.zInputMinusAmplitudeValue =
                  readout.selectedZRelativeSignValue * (Real.sqrt 2 / 2) ∧
                readout.plusBranchAmplitudeValue =
                    readout.zInputPlusAmplitudeValue ∧
                  readout.minusBranchAmplitudeValue =
                      readout.zInputMinusAmplitudeValue ∧
                    readout.coherentMultiplierBranchRetained = true ∧
                      PhysicalDieksJointMultiplierStateAt readout ∧
                        PhysicalDieksCoherenceReportAccurateAt readout ∧
                          readout.linearOutputDeterministic = true

def PhysicalDieksHalfSplitOrthogonalityAndBornStatisticsAt
    (readout : PhysicalNoCloningSourceReadout) : Prop :=
  readout.source = .dieks1982 ∧
    readout.derivation = .singletSpinMultiplierAndOccupationStatistics ∧
      readout.branch = .dieksHalfSplitOrthogonalityAndBornStatistics ∧
        readout.model = physicalDieksSpinReplicationModel ∧
          0 < readout.halfSplitOccupationValue ∧
            readout.burstParticleCountValue =
                2 * readout.halfSplitOccupationValue ∧
              readout.allPlusOccupationValue =
                  readout.burstParticleCountValue ∧
                readout.allMinusOccupationValue =
                    readout.burstParticleCountValue ∧
                  readout.halfSplitOrthogonalityRetained = true ∧
                    PhysicalDieksOccupationSectorSeparationAt readout ∧
                      PhysicalDieksOrthogonalityReportAccurateAt readout ∧
                        readout.halfSplitAmplitudeValue = 0 ∧
                          readout.allPlusProbabilityValue =
                              readout.plusBranchAmplitudeValue ^ 2 ∧
                            readout.allMinusProbabilityValue =
                                readout.minusBranchAmplitudeValue ^ 2 ∧
                              readout.halfSplitProbabilityValue =
                                  readout.halfSplitAmplitudeValue ^ 2 ∧
                                readout.allPlusProbabilityValue = 1 / 2 ∧
                                  readout.allMinusProbabilityValue = 1 / 2 ∧
                                    readout.halfSplitProbabilityValue = 0 ∧
                                      readout.allPlusProbabilityValue +
                                          readout.allMinusProbabilityValue +
                                            readout.halfSplitProbabilityValue = 1

def PhysicalDieksConditionalNaiveMultiplierPredictionAt
    (readout : PhysicalNoCloningSourceReadout) : Prop :=
  readout.source = .dieks1982 ∧
    readout.derivation = .singletSpinMultiplierAndOccupationStatistics ∧
      readout.branch = .dieksConditionalNaiveMultiplierPrediction ∧
        readout.model = physicalDieksSpinReplicationModel ∧
          readout.burstParticleCountValue = 4 ∧
            readout.naiveHalfSplitMultiplicityValue = 6 ∧
              readout.naiveSingleSpinProbabilityValue = 1 / 2 ∧
                readout.naiveHalfSplitProbabilityValue =
                    readout.naiveHalfSplitMultiplicityValue *
                      readout.naiveSingleSpinProbabilityValue ^ 4 ∧
                  0 < readout.naiveHalfSplitProbabilityValue ∧
                    readout.halfSplitProbabilityValue = 0 ∧
                      readout.naiveUniversalMultiplierPhysicallyRealizable = false ∧
                        readout.naiveConditionalSignalRetained = true ∧
                          readout.actualSuperluminalSignalEstablished = false

def PhysicalDieksSameDistributionAndSingleRunNoSignalAt
    (readout : PhysicalNoCloningSourceReadout) : Prop :=
  readout.source = .dieks1982 ∧
    readout.derivation = .singletSpinMultiplierAndOccupationStatistics ∧
      readout.branch = .dieksSameDistributionAndSingleRunNoSignal ∧
        readout.model = physicalDieksSpinReplicationModel ∧
          readout.xChoiceAllPlusProbabilityValue = 1 / 2 ∧
            readout.zChoiceAllPlusProbabilityValue = 1 / 2 ∧
              readout.xChoiceAllMinusProbabilityValue = 1 / 2 ∧
                readout.zChoiceAllMinusProbabilityValue = 1 / 2 ∧
                  readout.xChoiceAllPlusProbabilityValue =
                      readout.zChoiceAllPlusProbabilityValue ∧
                    readout.xChoiceAllMinusProbabilityValue =
                        readout.zChoiceAllMinusProbabilityValue ∧
                      readout.singleRunMessageEstablished = false ∧
                        readout.linearityEssentialForSingleRunCausalProtection = true ∧
                          readout.commutativityAloneSettlesSingleRunMultiplier = false

noncomputable def physicalWoottersNormalizedBasisReadout :
    PhysicalNoCloningSourceReadout where
  source := .woottersZurek1982
  derivation := .photonPolarizationApparatusAndTensorSquare
  branch := .woottersNormalizedPolarizationBasis
  model := physicalPolarizationReplicationModel
  verticalAmplitudeValue := 3 / 5
  horizontalAmplitudeValue := 4 / 5
  fortyFiveDegreeAmplitudeValue := Real.sqrt 2 / 2
  linearVerticalVerticalAmplitudeValue := 3 / 5
  linearVerticalHorizontalAmplitudeValue := 0
  linearHorizontalVerticalAmplitudeValue := 0
  linearHorizontalHorizontalAmplitudeValue := 4 / 5
  cloneVerticalVerticalAmplitudeValue := 9 / 25
  cloneVerticalHorizontalAmplitudeValue := 12 / 25
  cloneHorizontalVerticalAmplitudeValue := 12 / 25
  cloneHorizontalHorizontalAmplitudeValue := 16 / 25
  apparatusVerticalRecordValue := 0
  apparatusHorizontalRecordValue := 0
  reducedPhotonPurityValue := 1
  copiedBasisStateCountValue := 2
  stimulatedEmissionProbabilityValue := 1 / 2
  spontaneousEmissionProbabilityValue := 1 / 2
  randomSpontaneousVerticalProbabilityValue := 1 / 2
  randomSpontaneousHorizontalProbabilityValue := 1 / 2
  totalSingletSpinValue := 0
  xBasisInnerProductValue := 0
  burstParticleCountValue := 4
  allPlusOccupationValue := 4
  allPlusOppositeOccupationValue := 0
  allMinusOccupationValue := 4
  allMinusOppositeOccupationValue := 0
  halfSplitOccupationValue := 2
  halfSplitOppositeOccupationValue := 2
  allPlusMachineRecordValue := 0
  allMinusMachineRecordValue := 1
  selectedZRelativeSignValue := 1
  zInputPlusAmplitudeValue := Real.sqrt 2 / 2
  zInputMinusAmplitudeValue := Real.sqrt 2 / 2
  plusBranchAmplitudeValue := Real.sqrt 2 / 2
  minusBranchAmplitudeValue := Real.sqrt 2 / 2
  halfSplitAmplitudeValue := 0
  actualAllPlusSectorAmplitudeValue := Real.sqrt 2 / 2
  actualAllMinusSectorAmplitudeValue := Real.sqrt 2 / 2
  actualHalfSplitSectorAmplitudeValue := 0
  jointBranchCoherenceValue := 1 / 2
  allPlusProbabilityValue := 1 / 2
  allMinusProbabilityValue := 1 / 2
  halfSplitProbabilityValue := 0
  naiveHalfSplitMultiplicityValue := 6
  naiveSingleSpinProbabilityValue := 1 / 2
  naiveHalfSplitProbabilityValue := 3 / 8
  repeatedXChoiceExpectationValue := 0
  repeatedZChoiceExpectationValue := 0
  xChoiceAllPlusProbabilityValue := 1 / 2
  zChoiceAllPlusProbabilityValue := 1 / 2
  xChoiceAllMinusProbabilityValue := 1 / 2
  zChoiceAllMinusProbabilityValue := 1 / 2
  apparatusRecordsDistinguishable := false
  selectedBasisCopyingAllowed := true
  linearOutputDeterministic := true
  universalCloningEstablished := false
  spontaneousPolarizationIndependent := true
  stimulatedReplicationExperimentUnderway := true
  stimulatedReplicationExperimentCompleted := false
  perfectStimulatedAmplifierEstablished := false
  conditionalEprSignalRequiresImpossibleClone := true
  actualSuperluminalSignalEstablished := false
  generalizationToLinearQuantumSystemsRetained := true
  noCloningAloneProvesEveryNoSignallingTheorem := false
  spacelikeSeparationRetained := true
  xAndZMeasurementChoicesDistinct := true
  spacelikeMeasurementOperatorsCommute := true
  repeatedExperimentSignalEstablished := false
  coherentMultiplierBranchRetained := true
  halfSplitOrthogonalityRetained := true
  naiveUniversalMultiplierPhysicallyRealizable := false
  naiveConditionalSignalRetained := true
  singleRunMessageEstablished := false
  linearityEssentialForSingleRunCausalProtection := true
  commutativityAloneSettlesSingleRunMultiplier := false

noncomputable def physicalWoottersEqualApparatusReadout :=
  { physicalWoottersNormalizedBasisReadout with
    branch := .woottersEqualApparatusLinearOutput }

noncomputable def physicalWoottersDistinctApparatusReadout :=
  { physicalWoottersNormalizedBasisReadout with
    branch := .woottersDistinctApparatusMixedOutput
    apparatusHorizontalRecordValue := 1
    reducedPhotonPurityValue := 337 / 625
    apparatusRecordsDistinguishable := true }

noncomputable def physicalWoottersTensorSquareReadout :=
  { physicalWoottersNormalizedBasisReadout with
    branch := .woottersRequiredTensorSquareCrossTerms }

noncomputable def physicalWoottersEmissionNoiseReadout :=
  { physicalWoottersNormalizedBasisReadout with
    branch := .woottersStimulatedAndSpontaneousEmission }

noncomputable def physicalWoottersScopeReadout :=
  { physicalWoottersNormalizedBasisReadout with
    branch := .woottersSelectedBasisAndSignallingScope }

noncomputable def physicalDieksSingletReadout :=
  { physicalWoottersNormalizedBasisReadout with
    source := .dieks1982
    derivation := .singletSpinMultiplierAndOccupationStatistics
    branch := .dieksSingletAndDistinctMeasurementChoices
    model := physicalDieksSpinReplicationModel }

noncomputable def physicalDieksRepeatedCommutativityReadout :=
  { physicalDieksSingletReadout with
    branch := .dieksCommutingRepeatedMeasurementRoute }

noncomputable def physicalDieksSpinSuperpositionReadout :=
  { physicalDieksSingletReadout with
    branch := .dieksSpinSuperpositionAndBranchLinearity }

noncomputable def physicalDieksOccupationStatisticsReadout :=
  { physicalDieksSingletReadout with
    branch := .dieksHalfSplitOrthogonalityAndBornStatistics }

noncomputable def physicalDieksNaiveMultiplierReadout :=
  { physicalDieksSingletReadout with
    branch := .dieksConditionalNaiveMultiplierPrediction }

noncomputable def physicalDieksSingleRunNoSignalReadout :=
  { physicalDieksSingletReadout with
    branch := .dieksSameDistributionAndSingleRunNoSignal }

noncomputable def physicalWoottersAmplitudeNormalizationChangedControl :=
  { physicalWoottersNormalizedBasisReadout with
    verticalAmplitudeValue := 1 }

noncomputable def physicalWoottersFortyFiveAmplitudeChangedControl :=
  { physicalWoottersNormalizedBasisReadout with
    fortyFiveDegreeAmplitudeValue := 1 }

noncomputable def physicalWoottersBasisCopyCountErasedControl :=
  { physicalWoottersNormalizedBasisReadout with
    copiedBasisStateCountValue := 1 }

noncomputable def physicalWoottersLinearCrossTermInsertedControl :=
  { physicalWoottersEqualApparatusReadout with
    linearVerticalHorizontalAmplitudeValue := 12 / 25 }

noncomputable def physicalWoottersEqualRecordPurityChangedControl :=
  { physicalWoottersEqualApparatusReadout with
    reducedPhotonPurityValue := 337 / 625 }

noncomputable def physicalWoottersMixedRecordErasedControl :=
  { physicalWoottersDistinctApparatusReadout with
    apparatusHorizontalRecordValue := 0 }

noncomputable def physicalWoottersMixedOutputDeclaredPureControl :=
  { physicalWoottersDistinctApparatusReadout with
    reducedPhotonPurityValue := 1 }

noncomputable def physicalWoottersRequiredCrossTermErasedControl :=
  { physicalWoottersTensorSquareReadout with
    cloneVerticalHorizontalAmplitudeValue := 0 }

noncomputable def physicalWoottersRequiredDiagonalChangedControl :=
  { physicalWoottersTensorSquareReadout with
    cloneVerticalVerticalAmplitudeValue := 3 / 5 }

noncomputable def physicalWoottersSpontaneousProbabilityErasedControl :=
  { physicalWoottersEmissionNoiseReadout with
    spontaneousEmissionProbabilityValue := 0 }

noncomputable def physicalWoottersRandomPolarizationAlignedControl :=
  { physicalWoottersEmissionNoiseReadout with
    randomSpontaneousHorizontalProbabilityValue := 0 }

noncomputable def physicalWoottersEmissionExperimentDeclaredCompleteControl :=
  { physicalWoottersEmissionNoiseReadout with
    stimulatedReplicationExperimentCompleted := true }

noncomputable def physicalWoottersUniversalCloningDeclaredControl :=
  { physicalWoottersScopeReadout with
    universalCloningEstablished := true }

noncomputable def physicalWoottersNoCloningDeclaredUniversalCausalityControl :=
  { physicalWoottersScopeReadout with
    noCloningAloneProvesEveryNoSignallingTheorem := true }

noncomputable def physicalDieksSingletSpinChangedControl :=
  { physicalDieksSingletReadout with totalSingletSpinValue := 1 }

noncomputable def physicalDieksOrthogonalBasisDeclaredOverlappingControl :=
  { physicalDieksSingletReadout with xBasisInnerProductValue := 1 / 2 }

noncomputable def physicalDieksSpacelikeSeparationErasedControl :=
  { physicalDieksSingletReadout with spacelikeSeparationRetained := false }

noncomputable def physicalDieksMeasurementChoicesConflatedControl :=
  { physicalDieksSingletReadout with xAndZMeasurementChoicesDistinct := false }

noncomputable def physicalDieksCommutativityErasedControl :=
  { physicalDieksRepeatedCommutativityReadout with
    spacelikeMeasurementOperatorsCommute := false }

noncomputable def physicalDieksRepeatedExpectationChangedControl :=
  { physicalDieksRepeatedCommutativityReadout with
    repeatedZChoiceExpectationValue := 1 }

noncomputable def physicalDieksZAmplitudeChangedControl :=
  { physicalDieksSpinSuperpositionReadout with zInputPlusAmplitudeValue := 0 }

noncomputable def physicalDieksRelativeSignInvalidControl :=
  { physicalDieksSpinSuperpositionReadout with selectedZRelativeSignValue := 0 }

noncomputable def physicalDieksCoherentMultiplierBranchErasedControl :=
  { physicalDieksSpinSuperpositionReadout with
    coherentMultiplierBranchRetained := false }

noncomputable def physicalDieksJointCoherenceErasedControl :=
  { physicalDieksSpinSuperpositionReadout with
    jointBranchCoherenceValue := 0 }

noncomputable def physicalDieksJointSectorAmplitudeChangedControl :=
  { physicalDieksSpinSuperpositionReadout with
    actualAllPlusSectorAmplitudeValue := 0 }

noncomputable def physicalDieksEqualMachineRecordsReadout :=
  { physicalDieksSpinSuperpositionReadout with
    allMinusMachineRecordValue := 0 }

noncomputable def physicalDieksNegativeRelativePhaseReadout :=
  { physicalDieksSpinSuperpositionReadout with
    selectedZRelativeSignValue := -1
    zInputMinusAmplitudeValue := -(Real.sqrt 2 / 2)
    minusBranchAmplitudeValue := -(Real.sqrt 2 / 2)
    actualAllMinusSectorAmplitudeValue := -(Real.sqrt 2 / 2)
    jointBranchCoherenceValue := -1 / 2 }

noncomputable def physicalDieksHalfSplitOccupationChangedControl :=
  { physicalDieksOccupationStatisticsReadout with
    halfSplitOccupationValue := 1 }

noncomputable def physicalDieksHalfSplitAliasedOccupationControl :=
  { physicalDieksOccupationStatisticsReadout with
    halfSplitOccupationValue := 4
    halfSplitOppositeOccupationValue := 0 }

noncomputable def physicalDieksHalfSplitOrthogonalityErasedControl :=
  { physicalDieksOccupationStatisticsReadout with
    halfSplitOrthogonalityRetained := false }

noncomputable def physicalDieksHalfSplitProbabilityDeclaredPositiveControl :=
  { physicalDieksOccupationStatisticsReadout with
    halfSplitProbabilityValue := 3 / 8 }

noncomputable def physicalDieksAllPlusProbabilityChangedControl :=
  { physicalDieksOccupationStatisticsReadout with
    allPlusProbabilityValue := 3 / 4 }

noncomputable def physicalDieksNaiveHalfSplitProbabilityErasedControl :=
  { physicalDieksNaiveMultiplierReadout with
    naiveHalfSplitProbabilityValue := 0 }

noncomputable def physicalDieksImpossibleMultiplierDeclaredPhysicalControl :=
  { physicalDieksNaiveMultiplierReadout with
    naiveUniversalMultiplierPhysicallyRealizable := true }

noncomputable def physicalDieksRemoteChoiceDistributionChangedControl :=
  { physicalDieksSingleRunNoSignalReadout with
    zChoiceAllPlusProbabilityValue := 3 / 4 }

noncomputable def physicalDieksSingleRunMessageDeclaredControl :=
  { physicalDieksSingleRunNoSignalReadout with
    singleRunMessageEstablished := true }

noncomputable def physicalDieksCommutativityDeclaredSufficientControl :=
  { physicalDieksSingleRunNoSignalReadout with
    commutativityAloneSettlesSingleRunMultiplier := true }

def physicalNoCloningPossibility :
    PossibilityStatusContext PhysicalNoCloningScopeClaim PhysicalNoCloningSource where
  consideredPossibleAt
    | .stimulatedEmissionExperimentMayEventuallyReportResults,
        .woottersZurek1982 => True
    | _, _ => False

def physicalNoCloningEstablishment :
    EstablishmentStatusContext PhysicalNoCloningScopeClaim PhysicalNoCloningSource where
  establishedAt
    | .woottersArbitraryPolarizationAmplificationExcluded,
        .woottersZurek1982 => True
    | .woottersSelectedOrthogonalPolarizationsRemainCopyable,
        .woottersZurek1982 => True
    | .woottersEqualStimulatedAndRandomSpontaneousNoise,
        .woottersZurek1982 => True
    | .dieksRepeatedMeasurementNoSignalling, .dieks1982 => True
    | .dieksSingleRunNoSignallingFromLinearStatistics,
        .dieks1982 => True
    | _, _ => False

theorem physical_dieks_spin_multiplier_retains_orthogonal_basis_and_neutral_obstruction :
    physicalDieksSpinReplicationModel.system = .singletSpinElectron ∧
      physicalDieksSpinReplicationModel.firstBasisState = .xSpinPlus ∧
        physicalDieksSpinReplicationModel.secondBasisState = .xSpinMinus ∧
          physicalDieksSpinReplicationModel.superposedState = .zSpinPlus ∧
            physicalDieksSpinReplicationContext.EstablishedLinearStateReplicationObstructionAt
              physicalDieksSpinReplicationModel := by
  have outputUnique :
      physicalDieksSpinReplicationModel.SelectedEvolutionOutputUnique := by
    intro first second firstEvolution secondEvolution
    have firstIsLinear : first = .linearZSpinBranchBurst := by
      cases first <;>
        simp [physicalDieksSpinReplicationModel,
          physicalDieksSpinReplicationContext,
          physicalPolarizationReplicationContext, selectedModel, modelAt]
            at firstEvolution ⊢
    have secondIsLinear : second = .linearZSpinBranchBurst := by
      cases second <;>
        simp [physicalDieksSpinReplicationModel,
          physicalDieksSpinReplicationContext,
          physicalPolarizationReplicationContext, selectedModel, modelAt]
            at secondEvolution ⊢
    exact firstIsLinear.trans secondIsLinear.symm
  have noArbitraryReplicator :
      ¬physicalDieksSpinReplicationModel.ArbitraryStateReplicator := by
    intro replicator
    have copied := replicator .zSpinPlus trivial
    simp [physicalDieksSpinReplicationModel,
      physicalDieksSpinReplicationContext,
      physicalPolarizationReplicationContext,
      physicalReplicationCloneOutput, selectedModel, modelAt] at copied
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_, outputUnique, trivial,
    by decide, noArbitraryReplicator⟩
  simp [LinearStateReplicationModel.SelectedReplicationSetup,
    LinearStateReplicationModel.PairwiseDistinctSelectedStates,
    LinearStateReplicationModel.ReplicatesSelectedStateAt,
    physicalDieksSpinReplicationModel,
    physicalDieksSpinReplicationContext,
    physicalPolarizationReplicationContext,
    physicalReplicationCloneOutput, selectedModel, modelAt]

theorem physical_wootters_normalized_basis_retains_forty_five_degree_example :
    PhysicalWoottersNormalizedPolarizationBasisAt
        physicalWoottersNormalizedBasisReadout ∧
      physicalWoottersNormalizedBasisReadout.fortyFiveDegreeAmplitudeValue ^ 2 =
        1 / 2 := by
  have rootSquare : (Real.sqrt (2 : Real) / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  norm_num [PhysicalWoottersNormalizedPolarizationBasisAt,
    physicalWoottersNormalizedBasisReadout, rootSquare]
  rfl

theorem physical_wootters_equal_and_distinct_apparatus_records_change_photon_purity :
    PhysicalWoottersEqualApparatusLinearOutputAt
        physicalWoottersEqualApparatusReadout ∧
      PhysicalWoottersDistinctApparatusMixedOutputAt
          physicalWoottersDistinctApparatusReadout ∧
        physicalWoottersDistinctApparatusReadout.reducedPhotonPurityValue <
          physicalWoottersEqualApparatusReadout.reducedPhotonPurityValue := by
  norm_num [PhysicalWoottersEqualApparatusLinearOutputAt,
    PhysicalWoottersDistinctApparatusMixedOutputAt,
    physicalWoottersEqualApparatusReadout,
    physicalWoottersDistinctApparatusReadout,
    physicalWoottersNormalizedBasisReadout]

theorem physical_wootters_tensor_square_has_cross_terms_absent_from_linear_output :
    PhysicalWoottersRequiredTensorSquareCrossTermsAt
        physicalWoottersTensorSquareReadout ∧
      physicalWoottersTensorSquareReadout.cloneVerticalHorizontalAmplitudeValue =
          12 / 25 ∧
        physicalWoottersTensorSquareReadout.linearVerticalHorizontalAmplitudeValue =
          0 := by
  norm_num [PhysicalWoottersRequiredTensorSquareCrossTermsAt,
    physicalWoottersTensorSquareReadout,
    physicalWoottersNormalizedBasisReadout]

theorem physical_wootters_emission_noise_retains_random_companion_and_unfinished_experiment :
    PhysicalWoottersStimulatedAndSpontaneousEmissionAt
        physicalWoottersEmissionNoiseReadout ∧
      physicalWoottersEmissionNoiseReadout.stimulatedEmissionProbabilityValue =
          physicalWoottersEmissionNoiseReadout.spontaneousEmissionProbabilityValue ∧
        physicalWoottersEmissionNoiseReadout.stimulatedReplicationExperimentCompleted =
          false := by
  norm_num [PhysicalWoottersStimulatedAndSpontaneousEmissionAt,
    physicalWoottersEmissionNoiseReadout,
    physicalWoottersNormalizedBasisReadout]

theorem physical_dieks_singlet_and_repeated_commutativity_are_distinct_from_single_run :
    PhysicalDieksSingletAndDistinctMeasurementChoicesAt
        physicalDieksSingletReadout ∧
      PhysicalDieksCommutingRepeatedMeasurementRouteAt
          physicalDieksRepeatedCommutativityReadout ∧
        physicalDieksRepeatedCommutativityReadout.commutativityAloneSettlesSingleRunMultiplier =
          false := by
  norm_num [PhysicalDieksSingletAndDistinctMeasurementChoicesAt,
    PhysicalDieksCommutingRepeatedMeasurementRouteAt,
    physicalDieksSingletReadout,
    physicalDieksRepeatedCommutativityReadout,
    physicalWoottersNormalizedBasisReadout]

theorem physical_dieks_linear_branches_give_half_half_zero_occupation_probabilities :
    PhysicalDieksSpinSuperpositionAndBranchLinearityAt
        physicalDieksSpinSuperpositionReadout ∧
      PhysicalDieksHalfSplitOrthogonalityAndBornStatisticsAt
          physicalDieksOccupationStatisticsReadout ∧
        physicalDieksOccupationStatisticsReadout.halfSplitProbabilityValue =
          0 := by
  have rootSquare : (Real.sqrt (2 : Real) / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have rootProduct :
      (Real.sqrt (2 : Real) / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    simpa [pow_two] using rootSquare
  norm_num [PhysicalDieksSpinSuperpositionAndBranchLinearityAt,
    PhysicalDieksHalfSplitOrthogonalityAndBornStatisticsAt,
    PhysicalDieksJointMultiplierStateAt,
    PhysicalDieksOccupationSectorSeparationAt,
    PhysicalDieksCoherenceReportAccurateAt,
    PhysicalDieksOrthogonalityReportAccurateAt,
    physicalDieksSpinSuperpositionReadout,
    physicalDieksOccupationStatisticsReadout,
    physicalDieksSingletReadout,
    physicalWoottersNormalizedBasisReadout, rootSquare, rootProduct]

theorem physical_dieks_conditional_half_split_differs_from_actual_linear_burst :
    PhysicalDieksConditionalNaiveMultiplierPredictionAt
        physicalDieksNaiveMultiplierReadout ∧
      physicalDieksNaiveMultiplierReadout.naiveHalfSplitProbabilityValue =
          3 / 8 ∧
        physicalDieksNaiveMultiplierReadout.halfSplitProbabilityValue = 0 := by
  norm_num [PhysicalDieksConditionalNaiveMultiplierPredictionAt,
    physicalDieksNaiveMultiplierReadout,
    physicalDieksSingletReadout,
    physicalWoottersNormalizedBasisReadout]

theorem physical_dieks_identical_remote_choice_distributions_preclude_single_run_message :
    PhysicalDieksSameDistributionAndSingleRunNoSignalAt
        physicalDieksSingleRunNoSignalReadout ∧
      physicalDieksSingleRunNoSignalReadout.xChoiceAllPlusProbabilityValue =
          physicalDieksSingleRunNoSignalReadout.zChoiceAllPlusProbabilityValue ∧
        physicalDieksSingleRunNoSignalReadout.singleRunMessageEstablished =
          false := by
  norm_num [PhysicalDieksSameDistributionAndSingleRunNoSignalAt,
    physicalDieksSingleRunNoSignalReadout,
    physicalDieksSingletReadout,
    physicalWoottersNormalizedBasisReadout]

theorem wootters_normalization_forty_five_example_and_basis_copy_count_are_independent :
    PhysicalWoottersNormalizedPolarizationBasisAt
        physicalWoottersNormalizedBasisReadout ∧
      ¬PhysicalWoottersNormalizedPolarizationBasisAt
          physicalWoottersAmplitudeNormalizationChangedControl ∧
        ¬PhysicalWoottersNormalizedPolarizationBasisAt
            physicalWoottersFortyFiveAmplitudeChangedControl ∧
          ¬PhysicalWoottersNormalizedPolarizationBasisAt
              physicalWoottersBasisCopyCountErasedControl := by
  refine ⟨physical_wootters_normalized_basis_retains_forty_five_degree_example.1,
    ?_, ?_, ?_⟩
  · norm_num [PhysicalWoottersNormalizedPolarizationBasisAt,
      physicalWoottersAmplitudeNormalizationChangedControl,
      physicalWoottersNormalizedBasisReadout]
  · norm_num [PhysicalWoottersNormalizedPolarizationBasisAt,
      physicalWoottersFortyFiveAmplitudeChangedControl,
      physicalWoottersNormalizedBasisReadout]
  · norm_num [PhysicalWoottersNormalizedPolarizationBasisAt,
      physicalWoottersBasisCopyCountErasedControl,
      physicalWoottersNormalizedBasisReadout]

theorem wootters_apparatus_records_linear_cross_terms_and_mixed_purity_are_independent :
    PhysicalWoottersEqualApparatusLinearOutputAt
        physicalWoottersEqualApparatusReadout ∧
      ¬PhysicalWoottersEqualApparatusLinearOutputAt
          physicalWoottersLinearCrossTermInsertedControl ∧
        ¬PhysicalWoottersEqualApparatusLinearOutputAt
            physicalWoottersEqualRecordPurityChangedControl ∧
          PhysicalWoottersDistinctApparatusMixedOutputAt
              physicalWoottersDistinctApparatusReadout ∧
            ¬PhysicalWoottersDistinctApparatusMixedOutputAt
                physicalWoottersMixedRecordErasedControl ∧
              ¬PhysicalWoottersDistinctApparatusMixedOutputAt
                  physicalWoottersMixedOutputDeclaredPureControl := by
  norm_num [PhysicalWoottersEqualApparatusLinearOutputAt,
    PhysicalWoottersDistinctApparatusMixedOutputAt,
    physicalWoottersLinearCrossTermInsertedControl,
    physicalWoottersEqualRecordPurityChangedControl,
    physicalWoottersMixedRecordErasedControl,
    physicalWoottersMixedOutputDeclaredPureControl,
    physicalWoottersEqualApparatusReadout,
    physicalWoottersDistinctApparatusReadout,
    physicalWoottersNormalizedBasisReadout]

theorem wootters_required_tensor_cross_terms_and_diagonal_amplitudes_are_independent :
    PhysicalWoottersRequiredTensorSquareCrossTermsAt
        physicalWoottersTensorSquareReadout ∧
      ¬PhysicalWoottersRequiredTensorSquareCrossTermsAt
          physicalWoottersRequiredCrossTermErasedControl ∧
        ¬PhysicalWoottersRequiredTensorSquareCrossTermsAt
            physicalWoottersRequiredDiagonalChangedControl := by
  norm_num [PhysicalWoottersRequiredTensorSquareCrossTermsAt,
    physicalWoottersRequiredCrossTermErasedControl,
    physicalWoottersRequiredDiagonalChangedControl,
    physicalWoottersTensorSquareReadout,
    physicalWoottersNormalizedBasisReadout]

theorem wootters_random_emission_experiment_status_and_signalling_scope_are_independent :
    PhysicalWoottersStimulatedAndSpontaneousEmissionAt
        physicalWoottersEmissionNoiseReadout ∧
      ¬PhysicalWoottersStimulatedAndSpontaneousEmissionAt
          physicalWoottersSpontaneousProbabilityErasedControl ∧
        ¬PhysicalWoottersStimulatedAndSpontaneousEmissionAt
            physicalWoottersRandomPolarizationAlignedControl ∧
          ¬PhysicalWoottersStimulatedAndSpontaneousEmissionAt
              physicalWoottersEmissionExperimentDeclaredCompleteControl ∧
            PhysicalWoottersSelectedBasisAndSignallingScopeAt
                physicalWoottersScopeReadout ∧
              ¬PhysicalWoottersSelectedBasisAndSignallingScopeAt
                  physicalWoottersUniversalCloningDeclaredControl ∧
                ¬PhysicalWoottersSelectedBasisAndSignallingScopeAt
                    physicalWoottersNoCloningDeclaredUniversalCausalityControl := by
  norm_num [PhysicalWoottersStimulatedAndSpontaneousEmissionAt,
    PhysicalWoottersSelectedBasisAndSignallingScopeAt,
    physicalWoottersSpontaneousProbabilityErasedControl,
    physicalWoottersRandomPolarizationAlignedControl,
    physicalWoottersEmissionExperimentDeclaredCompleteControl,
    physicalWoottersUniversalCloningDeclaredControl,
    physicalWoottersNoCloningDeclaredUniversalCausalityControl,
    physicalWoottersEmissionNoiseReadout,
    physicalWoottersScopeReadout,
    physicalWoottersNormalizedBasisReadout]

theorem dieks_singlet_spin_orthogonal_basis_spacelike_separation_and_choices_are_independent :
    PhysicalDieksSingletAndDistinctMeasurementChoicesAt
        physicalDieksSingletReadout ∧
      ¬PhysicalDieksSingletAndDistinctMeasurementChoicesAt
          physicalDieksSingletSpinChangedControl ∧
        ¬PhysicalDieksSingletAndDistinctMeasurementChoicesAt
            physicalDieksOrthogonalBasisDeclaredOverlappingControl ∧
          ¬PhysicalDieksSingletAndDistinctMeasurementChoicesAt
              physicalDieksSpacelikeSeparationErasedControl ∧
            ¬PhysicalDieksSingletAndDistinctMeasurementChoicesAt
                physicalDieksMeasurementChoicesConflatedControl := by
  norm_num [PhysicalDieksSingletAndDistinctMeasurementChoicesAt,
    physicalDieksSingletSpinChangedControl,
    physicalDieksOrthogonalBasisDeclaredOverlappingControl,
    physicalDieksSpacelikeSeparationErasedControl,
    physicalDieksMeasurementChoicesConflatedControl,
    physicalDieksSingletReadout,
    physicalWoottersNormalizedBasisReadout]

theorem dieks_repeated_commutativity_and_coherent_spin_amplitudes_are_independent :
    PhysicalDieksCommutingRepeatedMeasurementRouteAt
        physicalDieksRepeatedCommutativityReadout ∧
      ¬PhysicalDieksCommutingRepeatedMeasurementRouteAt
          physicalDieksCommutativityErasedControl ∧
        ¬PhysicalDieksCommutingRepeatedMeasurementRouteAt
            physicalDieksRepeatedExpectationChangedControl ∧
          PhysicalDieksSpinSuperpositionAndBranchLinearityAt
              physicalDieksSpinSuperpositionReadout ∧
            ¬PhysicalDieksSpinSuperpositionAndBranchLinearityAt
                physicalDieksZAmplitudeChangedControl ∧
              ¬PhysicalDieksSpinSuperpositionAndBranchLinearityAt
                  physicalDieksRelativeSignInvalidControl ∧
                ¬PhysicalDieksSpinSuperpositionAndBranchLinearityAt
                    physicalDieksCoherentMultiplierBranchErasedControl := by
  have rootNonzero : Real.sqrt (2 : Real) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have rootSquare : (Real.sqrt (2 : Real) / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have rootProduct :
      (Real.sqrt (2 : Real) / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    simpa [pow_two] using rootSquare
  norm_num [PhysicalDieksCommutingRepeatedMeasurementRouteAt,
    PhysicalDieksSpinSuperpositionAndBranchLinearityAt,
    PhysicalDieksJointMultiplierStateAt,
    PhysicalDieksCoherenceReportAccurateAt,
    physicalDieksCommutativityErasedControl,
    physicalDieksRepeatedExpectationChangedControl,
    physicalDieksZAmplitudeChangedControl,
    physicalDieksRelativeSignInvalidControl,
    physicalDieksCoherentMultiplierBranchErasedControl,
    physicalDieksRepeatedCommutativityReadout,
    physicalDieksSpinSuperpositionReadout,
    physicalDieksSingletReadout,
    physicalWoottersNormalizedBasisReadout, rootNonzero, rootProduct]

theorem dieks_occupation_orthogonality_and_born_branch_probabilities_are_independent :
    PhysicalDieksHalfSplitOrthogonalityAndBornStatisticsAt
        physicalDieksOccupationStatisticsReadout ∧
      ¬PhysicalDieksHalfSplitOrthogonalityAndBornStatisticsAt
          physicalDieksHalfSplitOccupationChangedControl ∧
        ¬PhysicalDieksHalfSplitOrthogonalityAndBornStatisticsAt
            physicalDieksHalfSplitOrthogonalityErasedControl ∧
          ¬PhysicalDieksHalfSplitOrthogonalityAndBornStatisticsAt
              physicalDieksHalfSplitProbabilityDeclaredPositiveControl ∧
            ¬PhysicalDieksHalfSplitOrthogonalityAndBornStatisticsAt
                physicalDieksAllPlusProbabilityChangedControl := by
  have rootSquare : (Real.sqrt (2 : Real) / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  norm_num [PhysicalDieksHalfSplitOrthogonalityAndBornStatisticsAt,
    PhysicalDieksOccupationSectorSeparationAt,
    PhysicalDieksOrthogonalityReportAccurateAt,
    physicalDieksHalfSplitOccupationChangedControl,
    physicalDieksHalfSplitOrthogonalityErasedControl,
    physicalDieksHalfSplitProbabilityDeclaredPositiveControl,
    physicalDieksAllPlusProbabilityChangedControl,
    physicalDieksOccupationStatisticsReadout,
    physicalDieksSingletReadout,
    physicalWoottersNormalizedBasisReadout, rootSquare]

theorem dieks_joint_coherence_cannot_be_replaced_by_a_boolean_report :
    PhysicalDieksSpinSuperpositionAndBranchLinearityAt
        physicalDieksSpinSuperpositionReadout ∧
      physicalDieksSpinSuperpositionReadout.jointBranchCoherenceValue = 1 / 2 ∧
        physicalDieksJointCoherenceErasedControl.coherentMultiplierBranchRetained =
            true ∧
          ¬PhysicalDieksJointMultiplierStateAt
              physicalDieksJointCoherenceErasedControl ∧
            ¬PhysicalDieksCoherenceReportAccurateAt
                physicalDieksJointCoherenceErasedControl ∧
              ¬PhysicalDieksSpinSuperpositionAndBranchLinearityAt
                  physicalDieksJointCoherenceErasedControl ∧
                ¬PhysicalDieksJointMultiplierStateAt
                    physicalDieksJointSectorAmplitudeChangedControl := by
  have rootSquare : (Real.sqrt (2 : Real) / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have rootProduct :
      (Real.sqrt (2 : Real) / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    simpa [pow_two] using rootSquare
  norm_num [PhysicalDieksSpinSuperpositionAndBranchLinearityAt,
    PhysicalDieksJointMultiplierStateAt,
    PhysicalDieksCoherenceReportAccurateAt,
    physicalDieksJointCoherenceErasedControl,
    physicalDieksJointSectorAmplitudeChangedControl,
    physicalDieksSpinSuperpositionReadout, physicalDieksSingletReadout,
    physicalWoottersNormalizedBasisReadout, rootProduct]

theorem dieks_occupation_orthogonality_cannot_be_replaced_by_a_boolean_report :
    PhysicalDieksHalfSplitOrthogonalityAndBornStatisticsAt
        physicalDieksOccupationStatisticsReadout ∧
      physicalDieksHalfSplitAliasedOccupationControl.halfSplitOrthogonalityRetained =
          true ∧
        ¬PhysicalDieksOccupationSectorSeparationAt
            physicalDieksHalfSplitAliasedOccupationControl ∧
          ¬PhysicalDieksOrthogonalityReportAccurateAt
              physicalDieksHalfSplitAliasedOccupationControl ∧
            ¬PhysicalDieksHalfSplitOrthogonalityAndBornStatisticsAt
                physicalDieksHalfSplitAliasedOccupationControl := by
  have rootSquare : (Real.sqrt (2 : Real) / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  norm_num [PhysicalDieksHalfSplitOrthogonalityAndBornStatisticsAt,
    PhysicalDieksOccupationSectorSeparationAt,
    PhysicalDieksOrthogonalityReportAccurateAt,
    physicalDieksHalfSplitAliasedOccupationControl,
    physicalDieksOccupationStatisticsReadout, physicalDieksSingletReadout,
    physicalWoottersNormalizedBasisReadout, rootSquare]

theorem dieks_global_coherence_does_not_require_distinct_machine_records :
    PhysicalDieksSpinSuperpositionAndBranchLinearityAt
        physicalDieksEqualMachineRecordsReadout ∧
      physicalDieksEqualMachineRecordsReadout.allPlusMachineRecordValue =
          physicalDieksEqualMachineRecordsReadout.allMinusMachineRecordValue ∧
        physicalDieksEqualMachineRecordsReadout.jointBranchCoherenceValue =
          1 / 2 := by
  have rootSquare : (Real.sqrt (2 : Real) / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have rootProduct :
      (Real.sqrt (2 : Real) / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    simpa [pow_two] using rootSquare
  norm_num [PhysicalDieksSpinSuperpositionAndBranchLinearityAt,
    PhysicalDieksJointMultiplierStateAt,
    PhysicalDieksCoherenceReportAccurateAt,
    physicalDieksEqualMachineRecordsReadout,
    physicalDieksSpinSuperpositionReadout, physicalDieksSingletReadout,
    physicalWoottersNormalizedBasisReadout, rootProduct]

theorem dieks_opposite_joint_phases_preserve_occupation_probabilities :
    PhysicalDieksSpinSuperpositionAndBranchLinearityAt
        physicalDieksSpinSuperpositionReadout ∧
      PhysicalDieksSpinSuperpositionAndBranchLinearityAt
          physicalDieksNegativeRelativePhaseReadout ∧
        physicalDieksSpinSuperpositionReadout.allPlusProbabilityValue =
            physicalDieksNegativeRelativePhaseReadout.allPlusProbabilityValue ∧
          physicalDieksSpinSuperpositionReadout.allMinusProbabilityValue =
              physicalDieksNegativeRelativePhaseReadout.allMinusProbabilityValue ∧
            physicalDieksSpinSuperpositionReadout.jointBranchCoherenceValue =
                1 / 2 ∧
              physicalDieksNegativeRelativePhaseReadout.jointBranchCoherenceValue =
                -1 / 2 := by
  have rootSquare : (Real.sqrt (2 : Real) / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have rootProduct :
      (Real.sqrt (2 : Real) / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
    simpa [pow_two] using rootSquare
  norm_num [PhysicalDieksSpinSuperpositionAndBranchLinearityAt,
    PhysicalDieksJointMultiplierStateAt,
    PhysicalDieksCoherenceReportAccurateAt,
    physicalDieksNegativeRelativePhaseReadout,
    physicalDieksSpinSuperpositionReadout, physicalDieksSingletReadout,
    physicalWoottersNormalizedBasisReadout, rootProduct]

theorem dieks_naive_multiplier_remote_distribution_and_linearity_scope_are_independent :
    PhysicalDieksConditionalNaiveMultiplierPredictionAt
        physicalDieksNaiveMultiplierReadout ∧
      ¬PhysicalDieksConditionalNaiveMultiplierPredictionAt
          physicalDieksNaiveHalfSplitProbabilityErasedControl ∧
        ¬PhysicalDieksConditionalNaiveMultiplierPredictionAt
            physicalDieksImpossibleMultiplierDeclaredPhysicalControl ∧
          PhysicalDieksSameDistributionAndSingleRunNoSignalAt
              physicalDieksSingleRunNoSignalReadout ∧
            ¬PhysicalDieksSameDistributionAndSingleRunNoSignalAt
                physicalDieksRemoteChoiceDistributionChangedControl ∧
              ¬PhysicalDieksSameDistributionAndSingleRunNoSignalAt
                  physicalDieksSingleRunMessageDeclaredControl ∧
                ¬PhysicalDieksSameDistributionAndSingleRunNoSignalAt
                    physicalDieksCommutativityDeclaredSufficientControl := by
  norm_num [PhysicalDieksConditionalNaiveMultiplierPredictionAt,
    PhysicalDieksSameDistributionAndSingleRunNoSignalAt,
    physicalDieksNaiveHalfSplitProbabilityErasedControl,
    physicalDieksImpossibleMultiplierDeclaredPhysicalControl,
    physicalDieksRemoteChoiceDistributionChangedControl,
    physicalDieksSingleRunMessageDeclaredControl,
    physicalDieksCommutativityDeclaredSufficientControl,
    physicalDieksNaiveMultiplierReadout,
    physicalDieksSingleRunNoSignalReadout,
    physicalDieksSingletReadout,
    physicalWoottersNormalizedBasisReadout]

theorem no_cloning_source_overclaims_remain_epistemically_unestablished :
    ¬physicalNoCloningEstablishment.establishedAt
        .copyingTwoBasisStatesImpliesUniversalCloning
          .woottersZurek1982 ∧
      ¬physicalNoCloningEstablishment.establishedAt
          .distinctApparatusRecordsLeavePurePhotonOutput
            .woottersZurek1982 ∧
        ¬physicalNoCloningEstablishment.establishedAt
            .stimulatedEmissionExperimentAlreadyCompleted
              .woottersZurek1982 ∧
          ¬physicalNoCloningEstablishment.establishedAt
              .commutativityAloneSettlesNonlinearSingleRunMultiplier
                .dieks1982 ∧
            ¬physicalNoCloningEstablishment.establishedAt
                .naiveHalfSplitActuallyOccursInLinearBurst
                  .dieks1982 ∧
              ¬physicalNoCloningEstablishment.establishedAt
                  .identicalRemoteDistributionsTransmitMessage
                    .dieks1982 ∧
                physicalNoCloningPossibility.TentativeAt
                  physicalNoCloningEstablishment
                    .stimulatedEmissionExperimentMayEventuallyReportResults
                      .woottersZurek1982 := by
  simp [physicalNoCloningPossibility, physicalNoCloningEstablishment,
    PossibilityStatusContext.TentativeAt]

theorem
    no_cloning_sources_distinguish_photon_cross_terms_emission_spin_bursts_and_scope :
    PhysicalWoottersNormalizedPolarizationBasisAt
        physicalWoottersNormalizedBasisReadout ∧
      PhysicalWoottersEqualApparatusLinearOutputAt
          physicalWoottersEqualApparatusReadout ∧
        PhysicalWoottersDistinctApparatusMixedOutputAt
            physicalWoottersDistinctApparatusReadout ∧
          PhysicalWoottersRequiredTensorSquareCrossTermsAt
              physicalWoottersTensorSquareReadout ∧
            PhysicalWoottersStimulatedAndSpontaneousEmissionAt
                physicalWoottersEmissionNoiseReadout ∧
              PhysicalWoottersSelectedBasisAndSignallingScopeAt
                  physicalWoottersScopeReadout ∧
                PhysicalDieksSingletAndDistinctMeasurementChoicesAt
                    physicalDieksSingletReadout ∧
                  PhysicalDieksCommutingRepeatedMeasurementRouteAt
                      physicalDieksRepeatedCommutativityReadout ∧
                    PhysicalDieksSpinSuperpositionAndBranchLinearityAt
                        physicalDieksSpinSuperpositionReadout ∧
                      PhysicalDieksHalfSplitOrthogonalityAndBornStatisticsAt
                          physicalDieksOccupationStatisticsReadout ∧
                        PhysicalDieksConditionalNaiveMultiplierPredictionAt
                            physicalDieksNaiveMultiplierReadout ∧
                          PhysicalDieksSameDistributionAndSingleRunNoSignalAt
                              physicalDieksSingleRunNoSignalReadout ∧
                            physicalWoottersNormalizedBasisReadout.model.system ≠
                                physicalDieksSingletReadout.model.system ∧
                              ¬physicalNoCloningEstablishment.establishedAt
                                  .naiveHalfSplitActuallyOccursInLinearBurst
                                    .dieks1982 := by
  refine ⟨physical_wootters_normalized_basis_retains_forty_five_degree_example.1,
    physical_wootters_equal_and_distinct_apparatus_records_change_photon_purity.1,
    physical_wootters_equal_and_distinct_apparatus_records_change_photon_purity.2.1,
    physical_wootters_tensor_square_has_cross_terms_absent_from_linear_output.1,
    physical_wootters_emission_noise_retains_random_companion_and_unfinished_experiment.1,
    wootters_random_emission_experiment_status_and_signalling_scope_are_independent.2.2.2.2.1,
    physical_dieks_singlet_and_repeated_commutativity_are_distinct_from_single_run.1,
    physical_dieks_singlet_and_repeated_commutativity_are_distinct_from_single_run.2.1,
    physical_dieks_linear_branches_give_half_half_zero_occupation_probabilities.1,
    physical_dieks_linear_branches_give_half_half_zero_occupation_probabilities.2.1,
    physical_dieks_conditional_half_split_differs_from_actual_linear_burst.1,
    physical_dieks_identical_remote_choice_distributions_preclude_single_run_message.1,
    ?_, no_cloning_source_overclaims_remain_epistemically_unestablished.2.2.2.2.1⟩
  decide

end Countermodels

end LinearStateReplicationContext

end PhysicsLogic.Framework
