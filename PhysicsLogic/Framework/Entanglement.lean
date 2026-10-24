import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import PhysicsLogic.Paradigm.QuantumNonseparability
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Bipartite Entanglement

Entanglement is a technical property of a prepared composite quantum state,
not a synonym for correlation, spatial separation, measurement disturbance,
or a tripartite sharing inequality. A selected bipartite state must actually
be obtained from an identified parent state and have two distinct subsystem
roles. The general interface accepts an independently supplied physical
predicate; `FiniteQuantumState` realizes it by convex mixtures of actual
product density matrices.

Different papers certify nonseparability differently. A positive tangle
requires the separate calculation that separable states have zero tangle. A
positive marginal entropy certifies entanglement only for a pure joint state
and only with the separate pure-separable-state entropy bridge. Tensor
products, density matrices, partial traces, and convex decompositions have
a finite-dimensional realization below. General spectral and entropy
calculations remain explicit paper-local mathematical obligations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Paradigm.QuantumNonseparability

universe
  uDescription uParent uJoint uSubsystem uRegime uTheory uWorld
    uDerivation

/-- Physical state data and proposition-valued predicates, without proofs. -/
structure BipartiteEntanglementModel
    (Description : Type uDescription)
    (ParentState : Type uParent)
    (JointState : Type uJoint)
    (Subsystem : Type uSubsystem)
    (Regime : Type uRegime) where
  description : Description
  parentState : ParentState
  jointState : JointState
  firstSubsystem : Subsystem
  secondSubsystem : Subsystem
  regime : Regime
  validAt : Description -> Regime -> Prop
  parentStatePreparedAt : ParentState -> Description -> Regime -> Prop
  jointStateReducedFromAt :
    JointState -> ParentState -> Subsystem -> Subsystem -> Regime -> Prop
  separableAt : JointState -> Subsystem -> Subsystem -> Regime -> Prop
  classicallyCorrelatedAt :
    JointState -> Subsystem -> Subsystem -> Regime -> Prop
  jointStatePureAt : JointState -> Regime -> Prop
  witnessCalibrationAt :
    JointState -> Subsystem -> Subsystem -> Regime -> Prop
  witnessValue : JointState -> Real
  firstMarginalEntropy : JointState -> Real

/--
Proof-free physical indices selected by one calibrated bipartite-entanglement
route. Witness mathematics and separability calculations remain relations on
the model rather than fields of this constraint.
-/
structure BipartiteEntanglementConstraint
    (Description : Type uDescription)
    (ParentState : Type uParent)
    (JointState : Type uJoint)
    (Subsystem : Type uSubsystem)
    (Regime : Type uRegime) where
  description : Description
  parentState : ParentState
  jointState : JointState
  firstSubsystem : Subsystem
  secondSubsystem : Subsystem
  regime : Regime

/--
The shared physical constraint paired with one typed paper-local derivation.
The derivation token is proof-free; its realization relation is supplied by
the paper and is not inferred from the shared endpoint.
-/
structure BipartiteEntanglementDerivationConstraint
    (Description : Type uDescription)
    (ParentState : Type uParent)
    (JointState : Type uJoint)
    (Subsystem : Type uSubsystem)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  entanglementConstraint :
    BipartiteEntanglementConstraint
      Description ParentState JointState Subsystem Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The physical phenomenon explained by the calibrated witness route: one
prepared reduced bipartite state is nonseparable. No witness value or
paper-local calculation is stored in the phenomenon.
-/
structure NonseparableBipartiteStatePhenomenon
    (Description : Type uDescription)
    (ParentState : Type uParent)
    (JointState : Type uJoint)
    (Subsystem : Type uSubsystem)
    (Regime : Type uRegime) where
  description : Description
  parentState : ParentState
  jointState : JointState
  firstSubsystem : Subsystem
  secondSubsystem : Subsystem
  regime : Regime

/-- The theory is distinguished from the particular calculation model. -/
structure BipartiteEntanglementTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (ParentState : Type uParent)
    (JointState : Type uJoint)
    (Subsystem : Type uSubsystem)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    BipartiteEntanglementModel
      Description ParentState JointState Subsystem Regime

/-- The represented physical world is distinguished from theory and model. -/
structure BipartiteEntanglementWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (ParentState : Type uParent)
    (JointState : Type uJoint)
    (Subsystem : Type uSubsystem)
    (Regime : Type uRegime) where
  world : World
  model :
    BipartiteEntanglementModel
      Description ParentState JointState Subsystem Regime

inductive BipartiteEntanglementClaim where
  | selectedSemantics
  | validDescription
  | preparedParentState
  | distinctSubsystems
  | reducedJointState
  | selectedBipartiteSetup
  | positiveEntanglementWitness
  | separableWitnessBound
  | routeApplicable
  | stateNonseparable
  | stateEntangled
  | establishedEntanglement
deriving DecidableEq, Repr

/-- Paper-local meanings for the theory and represented-world claims. -/
structure BipartiteEntanglementInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (ParentState : Type uParent)
    (JointState : Type uJoint)
    (Subsystem : Type uSubsystem)
    (Regime : Type uRegime) where
  theoryUsesEntanglementModel :
    Theory ->
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime -> Prop
  entanglementModelRepresentsWorld :
    BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime ->
      World -> Prop
  theoryClaim :
    Theory ->
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime ->
      BipartiteEntanglementClaim -> Prop
  physicalClaim :
    World ->
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime ->
      BipartiteEntanglementClaim -> Prop

/-- Selected physical data and the exact relation families they interpret. -/
structure BipartiteEntanglementContext
    (Description : Type uDescription)
    (ParentState : Type uParent)
    (JointState : Type uJoint)
    (Subsystem : Type uSubsystem)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedParentState : ParentState
  selectedJointState : JointState
  selectedFirstSubsystem : Subsystem
  selectedSecondSubsystem : Subsystem
  selectedRegime : Regime
  validity : ValidityContext Description Regime
  parentStatePreparedAt : ParentState -> Description -> Regime -> Prop
  jointStateReducedFromAt :
    JointState -> ParentState -> Subsystem -> Subsystem -> Regime -> Prop
  separableAt : JointState -> Subsystem -> Subsystem -> Regime -> Prop
  classicallyCorrelatedAt :
    JointState -> Subsystem -> Subsystem -> Regime -> Prop
  jointStatePureAt : JointState -> Regime -> Prop
  witnessCalibrationAt :
    JointState -> Subsystem -> Subsystem -> Regime -> Prop
  witnessValue : JointState -> Real
  firstMarginalEntropy : JointState -> Real

def bipartiteEntanglementTheoryAt
    {Theory : Type uTheory} {Description : Type uDescription}
    {ParentState : Type uParent} {JointState : Type uJoint}
    {Subsystem : Type uSubsystem} {Regime : Type uRegime}
    (theory : Theory)
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime) :
    BipartiteEntanglementTheory
      Theory Description ParentState JointState Subsystem Regime :=
  ⟨theory, model⟩

def bipartiteEntanglementWorldAt
    {World : Type uWorld} {Description : Type uDescription}
    {ParentState : Type uParent} {JointState : Type uJoint}
    {Subsystem : Type uSubsystem} {Regime : Type uRegime}
    (world : World)
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime) :
    BipartiteEntanglementWorld
      World Description ParentState JointState Subsystem Regime :=
  ⟨world, model⟩

namespace BipartiteEntanglementModel

variable
  {Description : Type uDescription}
  {ParentState : Type uParent}
  {JointState : Type uJoint}
  {Subsystem : Type uSubsystem}
  {Regime : Type uRegime}

def SelectedBipartiteSetupAt
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime) : Prop :=
  model.validAt model.description model.regime /\
    model.parentStatePreparedAt
        model.parentState model.description model.regime /\
      model.firstSubsystem ≠ model.secondSubsystem /\
        model.jointStateReducedFromAt
          model.jointState model.parentState model.firstSubsystem
            model.secondSubsystem model.regime

def SeparableAt
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime) : Prop :=
  model.separableAt
    model.jointState model.firstSubsystem model.secondSubsystem model.regime

def ClassicallyCorrelatedAt
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime) : Prop :=
  model.classicallyCorrelatedAt
    model.jointState model.firstSubsystem model.secondSubsystem model.regime

def PureJointStateAt
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime) : Prop :=
  model.jointStatePureAt model.jointState model.regime

def PositiveEntanglementWitnessAt
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime) : Prop :=
  0 < model.witnessValue model.jointState

def SeparableWitnessUpperBoundAt
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime) : Prop :=
  model.witnessCalibrationAt
      model.jointState model.firstSubsystem model.secondSubsystem
        model.regime /\
    (model.SeparableAt -> model.witnessValue model.jointState <= 0)

def PositiveMarginalEntropyAt
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime) : Prop :=
  0 < model.firstMarginalEntropy model.jointState

def PureSeparableMarginalEntropyBridgeAt
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime) : Prop :=
  model.PureJointStateAt ->
    model.SeparableAt -> model.firstMarginalEntropy model.jointState = 0

/-- Nonseparability only becomes entanglement at an actual prepared pair. -/
def EntangledAt
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime) : Prop :=
  model.SelectedBipartiteSetupAt /\ Not model.SeparableAt

/-- The technical route has an actual state and an actual positive witness. -/
def NonvacuousBipartiteEntanglementAt
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime) : Prop :=
  model.SelectedBipartiteSetupAt /\
    model.PositiveEntanglementWitnessAt /\ Not model.SeparableAt

/-- The exact physical indices selected by this bipartite calculation. -/
def selectedBipartiteEntanglementConstraint
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime) :
    BipartiteEntanglementConstraint
      Description ParentState JointState Subsystem Regime where
  description := model.description
  parentState := model.parentState
  jointState := model.jointState
  firstSubsystem := model.firstSubsystem
  secondSubsystem := model.secondSubsystem
  regime := model.regime

/-- The selected physical indices paired with one paper-local derivation. -/
def selectedBipartiteEntanglementDerivationConstraint
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    BipartiteEntanglementDerivationConstraint
      Description ParentState JointState Subsystem Regime Derivation where
  entanglementConstraint := model.selectedBipartiteEntanglementConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The selected prepared nonseparable-pair phenomenon. -/
def selectedNonseparableBipartiteStatePhenomenon
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime) :
    NonseparableBipartiteStatePhenomenon
      Description ParentState JointState Subsystem Regime where
  description := model.description
  parentState := model.parentState
  jointState := model.jointState
  firstSubsystem := model.firstSubsystem
  secondSubsystem := model.secondSubsystem
  regime := model.regime

theorem positive_witness_and_separable_bound_exclude_separability
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime)
    (positive : model.PositiveEntanglementWitnessAt)
    (bound : model.SeparableWitnessUpperBoundAt) :
    Not model.SeparableAt := by
  intro separable
  have upper := bound.2 separable
  unfold PositiveEntanglementWitnessAt at positive
  linarith

theorem pure_joint_state_and_positive_marginal_exclude_separability
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime)
    (pure : model.PureJointStateAt)
    (positive : model.PositiveMarginalEntropyAt)
    (bridge : model.PureSeparableMarginalEntropyBridgeAt) :
    Not model.SeparableAt := by
  intro separable
  have vanishes := bridge pure separable
  unfold PositiveMarginalEntropyAt at positive
  linarith

/-- The technical state induces the broader paradigm-level composition. -/
def quantumNonseparabilityContext
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime) :
    QuantumNonseparabilityContext
      Description ParentState JointState Subsystem Regime where
  validity := { validAt := model.validAt }
  descriptionModelsCompositeAt := fun description parent regime =>
    model.parentStatePreparedAt parent description regime
  jointStateOfCompositeAt := fun joint parent regime =>
    model.jointStateReducedFromAt
      joint parent model.firstSubsystem model.secondSubsystem regime
  subsystemOfCompositeAt := fun subsystem parent regime =>
    parent = model.parentState /\ regime = model.regime /\
      (subsystem = model.firstSubsystem \/
        subsystem = model.secondSubsystem)
  separableAt := model.separableAt
  classicallyCorrelatedAt := model.classicallyCorrelatedAt

theorem prepared_bipartite_setup_realizes_paradigm_composite_setup
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime)
    (setup : model.SelectedBipartiteSetupAt) :
    model.quantumNonseparabilityContext.AdmissibleBipartiteCompositeAt
      model.description model.parentState model.jointState
        model.firstSubsystem model.secondSubsystem model.regime := by
  exact ⟨setup.1, setup.2.1, setup.2.2.2, setup.2.2.1,
    ⟨rfl, rfl, Or.inl rfl⟩, ⟨rfl, rfl, Or.inr rfl⟩⟩

theorem entangled_state_realizes_paradigm_quantum_nonseparability
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime)
    (entangled : model.EntangledAt) :
    model.quantumNonseparabilityContext.NonseparableCompositeAt
      model.description model.parentState model.jointState
        model.firstSubsystem model.secondSubsystem model.regime := by
  exact ⟨model.prepared_bipartite_setup_realizes_paradigm_composite_setup
    entangled.1, entangled.2⟩

theorem entangled_state_exhibits_inhabited_paradigm_nonseparability
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime)
    (entangled : model.EntangledAt) :
    model.quantumNonseparabilityContext.AdmitsQuantumNonseparabilityAt
      model.description model.parentState model.firstSubsystem
        model.secondSubsystem model.regime :=
  ⟨model.jointState,
    model.entangled_state_realizes_paradigm_quantum_nonseparability
      entangled⟩

end BipartiteEntanglementModel

namespace BipartiteEntanglementContext

variable
  {Description : Type uDescription}
  {ParentState : Type uParent}
  {JointState : Type uJoint}
  {Subsystem : Type uSubsystem}
  {Regime : Type uRegime}

def modelAt
    (context :
      BipartiteEntanglementContext
        Description ParentState JointState Subsystem Regime)
    (description : Description) (parent : ParentState) (joint : JointState)
    (first second : Subsystem) (regime : Regime) :
    BipartiteEntanglementModel
      Description ParentState JointState Subsystem Regime where
  description := description
  parentState := parent
  jointState := joint
  firstSubsystem := first
  secondSubsystem := second
  regime := regime
  validAt := context.validity.validAt
  parentStatePreparedAt := context.parentStatePreparedAt
  jointStateReducedFromAt := context.jointStateReducedFromAt
  separableAt := context.separableAt
  classicallyCorrelatedAt := context.classicallyCorrelatedAt
  jointStatePureAt := context.jointStatePureAt
  witnessCalibrationAt := context.witnessCalibrationAt
  witnessValue := context.witnessValue
  firstMarginalEntropy := context.firstMarginalEntropy

def selectedModel
    (context :
      BipartiteEntanglementContext
        Description ParentState JointState Subsystem Regime) :
    BipartiteEntanglementModel
      Description ParentState JointState Subsystem Regime :=
  context.modelAt context.selectedDescription context.selectedParentState
    context.selectedJointState context.selectedFirstSubsystem
      context.selectedSecondSubsystem context.selectedRegime

def SelectedBipartiteEntanglementSemanticsAt
    (context :
      BipartiteEntanglementContext
        Description ParentState JointState Subsystem Regime)
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime) : Prop :=
  model = context.selectedModel

/-- Exact model selection retains every physical index and relation family. -/
theorem selected_bipartite_entanglement_data_are_retained
    (context :
      BipartiteEntanglementContext
        Description ParentState JointState Subsystem Regime)
    {model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime}
    (selected : context.SelectedBipartiteEntanglementSemanticsAt model) :
    model.description = context.selectedDescription /\
      model.parentState = context.selectedParentState /\
        model.jointState = context.selectedJointState /\
          model.firstSubsystem = context.selectedFirstSubsystem /\
            model.secondSubsystem = context.selectedSecondSubsystem /\
              model.regime = context.selectedRegime /\
                model.validAt = context.validity.validAt /\
                  model.parentStatePreparedAt =
                      context.parentStatePreparedAt /\
                    model.jointStateReducedFromAt =
                        context.jointStateReducedFromAt /\
                      model.separableAt = context.separableAt /\
                        model.classicallyCorrelatedAt =
                            context.classicallyCorrelatedAt /\
                          model.jointStatePureAt = context.jointStatePureAt /\
                            model.witnessCalibrationAt =
                                context.witnessCalibrationAt /\
                              model.witnessValue = context.witnessValue /\
                                model.firstMarginalEntropy =
                                  context.firstMarginalEntropy := by
  rcases selected with rfl
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

def BipartiteEntanglementRouteApplicableAt
    (context :
      BipartiteEntanglementContext
        Description ParentState JointState Subsystem Regime)
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime) : Prop :=
  context.SelectedBipartiteEntanglementSemanticsAt model /\
    model.SelectedBipartiteSetupAt /\
      model.PositiveEntanglementWitnessAt /\
        model.SeparableWitnessUpperBoundAt

/--
Output-led established semantics retain the independent witness calibration
alongside the inhabited nonseparable endpoint. A completed endpoint cannot
manufacture that paper-local calibration, while the route wrapper itself is
still reconstructed downstream from retained physical facts.
-/
def EstablishedBipartiteEntanglementAt
    (context :
      BipartiteEntanglementContext
        Description ParentState JointState Subsystem Regime)
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime) : Prop :=
  context.SelectedBipartiteEntanglementSemanticsAt model /\
    model.NonvacuousBipartiteEntanglementAt /\
      model.witnessCalibrationAt
        model.jointState model.firstSubsystem model.secondSubsystem
          model.regime

/--
Ordinary structural explanation remembers only the complete calibrated-witness
route that necessitates a prepared nonseparable pair. It does not identify the
paper-local witness with tangle, entropy, or any other mathematical object.
-/
def toStructuralExplanationContext
    (context :
      BipartiteEntanglementContext
        Description ParentState JointState Subsystem Regime)
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime) :
    StructuralExplanationContext
      (BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime)
      (BipartiteEntanglementConstraint
        Description ParentState JointState Subsystem Regime)
      (NonseparableBipartiteStatePhenomenon
        Description ParentState JointState Subsystem Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model /\
      constraint = candidate.selectedBipartiteEntanglementConstraint /\
        regime = candidate.regime /\
          context.BipartiteEntanglementRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model /\
      phenomenon = candidate.selectedNonseparableBipartiteStatePhenomenon /\
        regime = candidate.regime /\
          candidate.NonvacuousBipartiteEntanglementAt

/--
Source-sensitive explanation retains the same ordinary route together with one
independently realized paper-local derivation token.
-/
def toSourceStructuralExplanationContext
    (context :
      BipartiteEntanglementContext
        Description ParentState JointState Subsystem Regime)
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime)
      (BipartiteEntanglementDerivationConstraint
        Description ParentState JointState Subsystem Regime Derivation)
      (NonseparableBipartiteStatePhenomenon
        Description ParentState JointState Subsystem Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model /\
      constraint =
          model.selectedBipartiteEntanglementDerivationConstraint
            sourceDerivation derivationObtains /\
        regime = model.regime /\
          derivationObtains sourceDerivation /\
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedBipartiteEntanglementConstraint regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- The complete common witness route structurally explains nonseparability. -/
def DirectStructuralBipartiteEntanglementExplanationAt
    (context :
      BipartiteEntanglementContext
        Description ParentState JointState Subsystem Regime)
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedNonseparableBipartiteStatePhenomenon model.regime

/-- Structural explanation retaining one realized paper-local derivation. -/
def SourceStructuralBipartiteEntanglementExplanationAt
    (context :
      BipartiteEntanglementContext
        Description ParentState JointState Subsystem Regime)
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains
      model model.selectedNonseparableBipartiteStatePhenomenon model.regime

def BipartiteEntanglementClaimHoldsAt
    (context :
      BipartiteEntanglementContext
        Description ParentState JointState Subsystem Regime)
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime)
    (claim : BipartiteEntanglementClaim) : Prop :=
  match claim with
  | .selectedSemantics =>
      context.SelectedBipartiteEntanglementSemanticsAt model
  | .validDescription => model.validAt model.description model.regime
  | .preparedParentState =>
      model.parentStatePreparedAt
        model.parentState model.description model.regime
  | .distinctSubsystems => model.firstSubsystem ≠ model.secondSubsystem
  | .reducedJointState =>
      model.jointStateReducedFromAt model.jointState model.parentState
        model.firstSubsystem model.secondSubsystem model.regime
  | .selectedBipartiteSetup => model.SelectedBipartiteSetupAt
  | .positiveEntanglementWitness => model.PositiveEntanglementWitnessAt
  | .separableWitnessBound => model.SeparableWitnessUpperBoundAt
  | .routeApplicable => context.BipartiteEntanglementRouteApplicableAt model
  | .stateNonseparable => Not model.SeparableAt
  | .stateEntangled => model.EntangledAt
  | .establishedEntanglement =>
      context.EstablishedBipartiteEntanglementAt model

def toTheoryModelContext
    (context :
      BipartiteEntanglementContext
        Description ParentState JointState Subsystem Regime)
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      BipartiteEntanglementInterpretation
        Theory World Description ParentState JointState Subsystem Regime) :
    TheoryModelContext
      (BipartiteEntanglementWorld
        World Description ParentState JointState Subsystem Regime)
      (BipartiteEntanglementTheory
        Theory Description ParentState JointState Subsystem Regime)
      (BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime)
      BipartiteEntanglementClaim Unit where
  modelOf := fun model theory =>
    model = theory.model /\
      interpretation.theoryUsesEntanglementModel theory.theory model
  represents := fun model world _ =>
    model = world.model /\
      interpretation.entanglementModelRepresentsWorld model world.world
  modelEntails := fun model claim _ =>
    context.BipartiteEntanglementClaimHoldsAt model claim
  theoryEntails := fun theory claim _ =>
    interpretation.theoryClaim theory.theory theory.model claim
  trueIn := fun world claim _ =>
    interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    (context :
      BipartiteEntanglementContext
        Description ParentState JointState Subsystem Regime)
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      BipartiteEntanglementInterpretation
        Theory World Description ParentState JointState Subsystem Regime)
    (theory : Theory) (world : World)
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime) : Prop :=
  (context.toTheoryModelContext interpretation).ModelConclusionsTransferToTheory
      model (bipartiteEntanglementTheoryAt theory model) () /\
    (context.toTheoryModelContext interpretation).ModelConclusionsAreWorldSound
      model (bipartiteEntanglementWorldAt world model) ()

def TheoryModelGroundedBipartiteEntanglementAt
    (context :
      BipartiteEntanglementContext
        Description ParentState JointState Subsystem Regime)
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      BipartiteEntanglementInterpretation
        Theory World Description ParentState JointState Subsystem Regime)
    (theory : Theory) (world : World)
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime) : Prop :=
  context.EstablishedBipartiteEntanglementAt model /\
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_positive_witness_and_bound_make_entanglement_route_applicable
    (context :
      BipartiteEntanglementContext
        Description ParentState JointState Subsystem Regime)
    (model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime)
    (selected : context.SelectedBipartiteEntanglementSemanticsAt model)
    (setup : model.SelectedBipartiteSetupAt)
    (positive : model.PositiveEntanglementWitnessAt)
    (bound : model.SeparableWitnessUpperBoundAt) :
    context.BipartiteEntanglementRouteApplicableAt model :=
  ⟨selected, setup, positive, bound⟩

theorem applicable_witness_route_establishes_bipartite_entanglement
    (context :
      BipartiteEntanglementContext
        Description ParentState JointState Subsystem Regime)
    {model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime}
    (applicable : context.BipartiteEntanglementRouteApplicableAt model) :
    context.EstablishedBipartiteEntanglementAt model := by
  exact ⟨applicable.1,
    ⟨applicable.2.1, applicable.2.2.1,
      model.positive_witness_and_separable_bound_exclude_separability
        applicable.2.2.1 applicable.2.2.2⟩,
    applicable.2.2.2.1⟩

/--
The complete calibrated-witness route gives an ordinary structural explanation
of the prepared nonseparable pair, without retaining paper-local provenance.
-/
theorem
    applicable_witness_route_realizes_structural_bipartite_entanglement_explanation
    (context :
      BipartiteEntanglementContext
        Description ParentState JointState Subsystem Regime)
    {model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime}
    (applicable : context.BipartiteEntanglementRouteApplicableAt model) :
    context.DirectStructuralBipartiteEntanglementExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedBipartiteEntanglementConstraint
      model.selectedNonseparableBipartiteStatePhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateApplicable⟩
    exact
      ⟨rfl, rfl, rfl,
        (context.applicable_witness_route_establishes_bipartite_entanglement
          candidateApplicable).2.1⟩

/--
A realized source derivation and the raw applicable witness route give the
source-sensitive explanation without consuming an established endpoint.
-/
theorem
    source_derivation_and_applicable_witness_route_realize_source_structural_bipartite_entanglement_explanation
    (context :
      BipartiteEntanglementContext
        Description ParentState JointState Subsystem Regime)
    {model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.BipartiteEntanglementRouteApplicableAt model) :
    context.SourceStructuralBipartiteEntanglementExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
    (model.selectedBipartiteEntanglementDerivationConstraint
      sourceDerivation derivationObtains)
    model.selectedNonseparableBipartiteStatePhenomenon model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized, rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _sourceConstraint, _sourceRegime, _sourceRealized,
        _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime,
          candidateApplicable⟩
    exact
      ⟨rfl, rfl, rfl,
        (context.applicable_witness_route_establishes_bipartite_entanglement
          candidateApplicable).2.1⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_bipartite_entanglement_explanation_exposes_derivation
    (context :
      BipartiteEntanglementContext
        Description ParentState JointState Subsystem Regime)
    {model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralBipartiteEntanglementExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/--
Forgetting paper-local provenance retains the ordinary calibrated-witness
explanation.
-/
theorem
    source_structural_bipartite_entanglement_explanation_entails_ordinary_explanation
    (context :
      BipartiteEntanglementContext
        Description ParentState JointState Subsystem Regime)
    {model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralBipartiteEntanglementExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralBipartiteEntanglementExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  rcases satisfies with
    ⟨_sameModel, _sourceConstraint, _sourceRegime, _sourceRealized,
      _ordinaryCandidate, _ordinaryConstraint, _ordinaryRegime, applicable⟩
  exact
    context
      |>.applicable_witness_route_realizes_structural_bipartite_entanglement_explanation
        applicable

/-- Structural explanation entails the actual prepared nonseparable endpoint. -/
theorem
    structural_bipartite_entanglement_explanation_entails_nonvacuous_state
    (context :
      BipartiteEntanglementContext
        Description ParentState JointState Subsystem Regime)
    {model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime}
    (explanation :
      context.DirectStructuralBipartiteEntanglementExplanationAt model) :
    model.NonvacuousBipartiteEntanglementAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedNonseparableBipartiteStatePhenomenon model.regime
        explanation
  exact obtains.2.2.2

theorem established_entanglement_exhibits_nonvacuous_bipartite_state
    (context :
      BipartiteEntanglementContext
        Description ParentState JointState Subsystem Regime)
    {model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime}
    (established : context.EstablishedBipartiteEntanglementAt model) :
    model.NonvacuousBipartiteEntanglementAt :=
  established.2.1

theorem established_entanglement_exposes_prepared_reduced_nonseparable_state
    (context :
      BipartiteEntanglementContext
        Description ParentState JointState Subsystem Regime)
    {model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime}
    (established : context.EstablishedBipartiteEntanglementAt model) :
    model.SelectedBipartiteSetupAt /\
      model.PositiveEntanglementWitnessAt /\ model.EntangledAt :=
  ⟨established.2.1.1, established.2.1.2.1,
    established.2.1.1, established.2.1.2.2⟩

theorem established_entanglement_realizes_every_shared_claim
    (context :
      BipartiteEntanglementContext
        Description ParentState JointState Subsystem Regime)
    {model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime}
    (established : context.EstablishedBipartiteEntanglementAt model) :
    forall claim, context.BipartiteEntanglementClaimHoldsAt model claim := by
  have selected := established.1
  have setup := established.2.1.1
  have positive := established.2.1.2.1
  have calibration := established.2.2
  have nonseparable := established.2.1.2.2
  have bound : model.SeparableWitnessUpperBoundAt :=
    ⟨calibration, fun separable => False.elim (nonseparable separable)⟩
  have route : context.BipartiteEntanglementRouteApplicableAt model :=
    ⟨selected, setup, positive, bound⟩
  intro claim
  cases claim with
  | selectedSemantics => exact selected
  | validDescription => exact setup.1
  | preparedParentState => exact setup.2.1
  | distinctSubsystems => exact setup.2.2.1
  | reducedJointState => exact setup.2.2.2
  | selectedBipartiteSetup => exact setup
  | positiveEntanglementWitness => exact positive
  | separableWitnessBound => exact bound
  | routeApplicable => exact route
  | stateNonseparable => exact nonseparable
  | stateEntangled => exact ⟨setup, nonseparable⟩
  | establishedEntanglement => exact established

theorem entanglement_model_inputs_establish_theory_model_grounding
    (context :
      BipartiteEntanglementContext
        Description ParentState JointState Subsystem Regime)
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      BipartiteEntanglementInterpretation
        Theory World Description ParentState JointState Subsystem Regime)
    {theory : Theory} {world : World}
    {model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime}
    (theoryUse : interpretation.theoryUsesEntanglementModel theory model)
    (worldRepresentation :
      interpretation.entanglementModelRepresentsWorld model world)
    (theoryTransfer : forall claim,
      context.BipartiteEntanglementClaimHoldsAt model claim ->
        interpretation.theoryClaim theory model claim)
    (worldTransfer : forall claim,
      context.BipartiteEntanglementClaimHoldsAt model claim ->
        interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  exact ⟨⟨⟨rfl, theoryUse⟩, theoryTransfer⟩,
    ⟨⟨rfl, worldRepresentation⟩, worldTransfer⟩⟩

theorem established_entanglement_and_grounding_establish_grounded_result
    (context :
      BipartiteEntanglementContext
        Description ParentState JointState Subsystem Regime)
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      BipartiteEntanglementInterpretation
        Theory World Description ParentState JointState Subsystem Regime)
    {theory : Theory} {world : World}
    {model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime}
    (established : context.EstablishedBipartiteEntanglementAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedBipartiteEntanglementAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_entanglement_transfers_every_shared_claim
    (context :
      BipartiteEntanglementContext
        Description ParentState JointState Subsystem Regime)
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      BipartiteEntanglementInterpretation
        Theory World Description ParentState JointState Subsystem Regime)
    {theory : Theory} {world : World}
    {model :
      BipartiteEntanglementModel
        Description ParentState JointState Subsystem Regime}
    (grounded :
      context.TheoryModelGroundedBipartiteEntanglementAt
        interpretation theory world model) :
    forall claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (bipartiteEntanglementTheoryAt theory model) claim () /\
        (context.toTheoryModelContext interpretation).trueIn
          (bipartiteEntanglementWorldAt world model) claim () := by
  intro claim
  have consequence :=
    context.established_entanglement_realizes_every_shared_claim
      grounded.1 claim
  exact ⟨grounded.2.1.2 claim consequence,
    grounded.2.2.2 claim consequence⟩

namespace Countermodels

/-- Finite physical readout with independent preparation and reduction data. -/
structure FiniteBipartiteReadout where
  firstSubsystemId : Nat
  secondSubsystemId : Nat
  preparationWeight : Real
  reductionResidual : Real
  separableMixtureWeight : Real
  classicalCorrelationValue : Real
  witness : Real
  witnessCalibrationResidual : Real
  jointPurityResidual : Real
  marginalEntropy : Real

def selectedReadoutContext (readout : FiniteBipartiteReadout) :
    BipartiteEntanglementContext
      FiniteBipartiteReadout FiniteBipartiteReadout
        FiniteBipartiteReadout Nat Unit where
  selectedDescription := readout
  selectedParentState := readout
  selectedJointState := readout
  selectedFirstSubsystem := readout.firstSubsystemId
  selectedSecondSubsystem := readout.secondSubsystemId
  selectedRegime := ()
  validity := { validAt := fun description _ => description = readout }
  parentStatePreparedAt := fun parent description _ =>
    parent = description /\ parent.preparationWeight = 1
  jointStateReducedFromAt := fun joint parent first second _ =>
    joint = parent /\ joint.reductionResidual = 0 /\
      first = joint.firstSubsystemId /\ second = joint.secondSubsystemId
  separableAt := fun joint _ _ _ => joint.separableMixtureWeight = 1
  classicallyCorrelatedAt := fun joint _ _ _ =>
    0 < joint.classicalCorrelationValue
  jointStatePureAt := fun joint _ => joint.jointPurityResidual = 0
  witnessCalibrationAt := fun joint _ _ _ =>
    joint.witnessCalibrationResidual = 0
  witnessValue := fun joint => joint.witness
  firstMarginalEntropy := fun joint => joint.marginalEntropy

def classicallyCorrelatedSeparable : FiniteBipartiteReadout where
  firstSubsystemId := 0
  secondSubsystemId := 1
  preparationWeight := 1
  reductionResidual := 0
  separableMixtureWeight := 1
  classicalCorrelationValue := 1
  witness := 0
  witnessCalibrationResidual := 0
  jointPurityResidual := 1
  marginalEntropy := 1

theorem classical_correlation_does_not_imply_entanglement :
    let model := (selectedReadoutContext
      classicallyCorrelatedSeparable).selectedModel
    model.SelectedBipartiteSetupAt /\
      model.ClassicallyCorrelatedAt /\ model.SeparableAt /\
        Not model.EntangledAt := by
  dsimp [selectedReadoutContext, selectedModel, modelAt,
    BipartiteEntanglementModel.SelectedBipartiteSetupAt,
    BipartiteEntanglementModel.ClassicallyCorrelatedAt,
    BipartiteEntanglementModel.SeparableAt,
    BipartiteEntanglementModel.EntangledAt,
    classicallyCorrelatedSeparable]
  norm_num

def labelsWithoutPreparation : FiniteBipartiteReadout :=
  { classicallyCorrelatedSeparable with
    preparationWeight := 0
    separableMixtureWeight := 0
    witness := 1 }

theorem distinct_subsystem_labels_do_not_prepare_a_quantum_state :
    let model := (selectedReadoutContext labelsWithoutPreparation).selectedModel
    model.firstSubsystem ≠ model.secondSubsystem /\
      model.PositiveEntanglementWitnessAt /\
        Not model.SelectedBipartiteSetupAt /\
          Not model.NonvacuousBipartiteEntanglementAt := by
  dsimp [selectedReadoutContext, selectedModel, modelAt,
    BipartiteEntanglementModel.SelectedBipartiteSetupAt,
    BipartiteEntanglementModel.PositiveEntanglementWitnessAt,
    BipartiteEntanglementModel.NonvacuousBipartiteEntanglementAt,
    labelsWithoutPreparation, classicallyCorrelatedSeparable]
  norm_num

def preparedWithoutReduction : FiniteBipartiteReadout :=
  { classicallyCorrelatedSeparable with
    reductionResidual := 1
    separableMixtureWeight := 0
    witness := 1 }

theorem prepared_state_does_not_supply_its_selected_subsystem_reduction :
    let model := (selectedReadoutContext preparedWithoutReduction).selectedModel
    model.parentStatePreparedAt
        model.parentState model.description model.regime /\
      model.PositiveEntanglementWitnessAt /\
        Not model.SelectedBipartiteSetupAt := by
  dsimp [selectedReadoutContext, selectedModel, modelAt,
    BipartiteEntanglementModel.SelectedBipartiteSetupAt,
    BipartiteEntanglementModel.PositiveEntanglementWitnessAt,
    preparedWithoutReduction, classicallyCorrelatedSeparable]
  norm_num

def uncalibratedSeparableWitness : FiniteBipartiteReadout :=
  { classicallyCorrelatedSeparable with
    witness := 1
    witnessCalibrationResidual := 1 }

theorem positive_number_without_separable_bound_does_not_witness_entanglement :
    let model :=
      (selectedReadoutContext uncalibratedSeparableWitness).selectedModel
    model.SelectedBipartiteSetupAt /\
      model.PositiveEntanglementWitnessAt /\ model.SeparableAt /\
        Not model.SeparableWitnessUpperBoundAt /\
          Not model.EntangledAt := by
  dsimp [selectedReadoutContext, selectedModel, modelAt,
    BipartiteEntanglementModel.SelectedBipartiteSetupAt,
    BipartiteEntanglementModel.PositiveEntanglementWitnessAt,
    BipartiteEntanglementModel.SeparableAt,
    BipartiteEntanglementModel.SeparableWitnessUpperBoundAt,
    BipartiteEntanglementModel.EntangledAt,
    uncalibratedSeparableWitness, classicallyCorrelatedSeparable]
  norm_num

theorem mixed_joint_state_with_positive_marginal_can_be_separable :
    let model :=
      (selectedReadoutContext classicallyCorrelatedSeparable).selectedModel
    model.SelectedBipartiteSetupAt /\
      model.PositiveMarginalEntropyAt /\ model.SeparableAt /\
        Not model.PureJointStateAt /\ Not model.EntangledAt := by
  dsimp [selectedReadoutContext, selectedModel, modelAt,
    BipartiteEntanglementModel.SelectedBipartiteSetupAt,
    BipartiteEntanglementModel.PositiveMarginalEntropyAt,
    BipartiteEntanglementModel.SeparableAt,
    BipartiteEntanglementModel.PureJointStateAt,
    BipartiteEntanglementModel.EntangledAt,
    classicallyCorrelatedSeparable]
  norm_num

def unsupportedPureMarginalInference : FiniteBipartiteReadout :=
  { classicallyCorrelatedSeparable with jointPurityResidual := 0 }

theorem purity_and_positive_marginal_require_the_separability_entropy_bridge :
    let model :=
      (selectedReadoutContext unsupportedPureMarginalInference).selectedModel
    model.SelectedBipartiteSetupAt /\ model.PureJointStateAt /\
      model.PositiveMarginalEntropyAt /\ model.SeparableAt /\
        Not model.PureSeparableMarginalEntropyBridgeAt := by
  dsimp [selectedReadoutContext, selectedModel, modelAt,
    BipartiteEntanglementModel.SelectedBipartiteSetupAt,
    BipartiteEntanglementModel.PureJointStateAt,
    BipartiteEntanglementModel.PositiveMarginalEntropyAt,
    BipartiteEntanglementModel.SeparableAt,
    BipartiteEntanglementModel.PureSeparableMarginalEntropyBridgeAt,
    unsupportedPureMarginalInference, classicallyCorrelatedSeparable]
  norm_num

def certifiedEntangledPair : FiniteBipartiteReadout :=
  { classicallyCorrelatedSeparable with
    separableMixtureWeight := 0
    witness := 1
    jointPurityResidual := 0 }

def nonseparableWithoutWitnessCalibration : FiniteBipartiteReadout :=
  { certifiedEntangledPair with witnessCalibrationResidual := 1 }

theorem
    nonseparable_positive_state_without_witness_calibration_does_not_complete_route :
    let context :=
      selectedReadoutContext nonseparableWithoutWitnessCalibration
    let model := context.selectedModel
    model.NonvacuousBipartiteEntanglementAt /\
      Not model.SeparableWitnessUpperBoundAt /\
        Not (context.BipartiteEntanglementRouteApplicableAt model) /\
          Not (context.EstablishedBipartiteEntanglementAt model) := by
  dsimp [selectedReadoutContext, selectedModel, modelAt,
    BipartiteEntanglementRouteApplicableAt,
    SelectedBipartiteEntanglementSemanticsAt,
    EstablishedBipartiteEntanglementAt,
    BipartiteEntanglementModel.SelectedBipartiteSetupAt,
    BipartiteEntanglementModel.PositiveEntanglementWitnessAt,
    BipartiteEntanglementModel.SeparableWitnessUpperBoundAt,
    BipartiteEntanglementModel.NonvacuousBipartiteEntanglementAt,
    BipartiteEntanglementModel.SeparableAt,
    nonseparableWithoutWitnessCalibration, certifiedEntangledPair,
    classicallyCorrelatedSeparable]
  norm_num

theorem prepared_nonseparable_positive_witness_is_genuinely_realized :
    let context := selectedReadoutContext certifiedEntangledPair
    let model := context.selectedModel
    context.BipartiteEntanglementRouteApplicableAt model /\
      context.EstablishedBipartiteEntanglementAt model /\
        model.EntangledAt := by
  dsimp [selectedReadoutContext, selectedModel, modelAt,
    BipartiteEntanglementRouteApplicableAt,
    SelectedBipartiteEntanglementSemanticsAt,
    EstablishedBipartiteEntanglementAt,
    BipartiteEntanglementModel.SelectedBipartiteSetupAt,
    BipartiteEntanglementModel.PositiveEntanglementWitnessAt,
    BipartiteEntanglementModel.SeparableWitnessUpperBoundAt,
    BipartiteEntanglementModel.NonvacuousBipartiteEntanglementAt,
    BipartiteEntanglementModel.EntangledAt,
    BipartiteEntanglementModel.SeparableAt,
    certifiedEntangledPair, classicallyCorrelatedSeparable]
  norm_num

/-- A deliberately absent source token for the provenance countermodel. -/
inductive MissingEntanglementDerivation where
  | absent
deriving DecidableEq, Repr

def missingEntanglementDerivationObtains :
    MissingEntanglementDerivation -> Prop
  | .absent => False

/--
Completing the calibrated witness route and its ordinary explanation does not
manufacture a paper-local derivation.
-/
theorem
    completed_entanglement_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    let context := selectedReadoutContext certifiedEntangledPair
    let model := context.selectedModel
    context.EstablishedBipartiteEntanglementAt model /\
      context.DirectStructuralBipartiteEntanglementExplanationAt model /\
        ¬context.SourceStructuralBipartiteEntanglementExplanationAt
          model .absent missingEntanglementDerivationObtains := by
  dsimp
  have realized :=
    prepared_nonseparable_positive_witness_is_genuinely_realized
  refine ⟨realized.2.1, ?_, ?_⟩
  · exact
      (selectedReadoutContext certifiedEntangledPair)
        |>.applicable_witness_route_realizes_structural_bipartite_entanglement_explanation
          realized.1
  · intro sourceExplanation
    have missing :=
      (selectedReadoutContext certifiedEntangledPair)
        |>.source_structural_bipartite_entanglement_explanation_exposes_derivation
          sourceExplanation
    change False at missing
    exact missing

inductive PhysicalEntanglementDescription where
  | laboratoryPair
  | horizonPair
deriving DecidableEq, Repr

inductive PhysicalEntanglementParent where
  | preparedTripartite
  | oldHoleState
deriving DecidableEq, Repr

inductive PhysicalEntanglementJoint where
  | reducedLaboratoryPair
  | reducedLaboratoryPairAC
  | reducedHorizonPair
  | reducedLateEarlyPair
  | reducedLateInteriorPair
  | classicalMixture
  | classicalMixtureAC
deriving DecidableEq, Repr

inductive PhysicalEntanglementSubsystem where
  | firstQubit
  | secondQubit
  | thirdQubit
  | interiorMode
  | earlyRadiation
  | outgoingLateMode
deriving DecidableEq, Repr

inductive PhysicalEntanglementRegime where
  | laboratory
  | horizon
deriving DecidableEq, Repr

def physicalBipartiteEntanglementContext :
    BipartiteEntanglementContext
      PhysicalEntanglementDescription PhysicalEntanglementParent
        PhysicalEntanglementJoint PhysicalEntanglementSubsystem
          PhysicalEntanglementRegime where
  selectedDescription := .laboratoryPair
  selectedParentState := .preparedTripartite
  selectedJointState := .reducedLaboratoryPair
  selectedFirstSubsystem := .firstQubit
  selectedSecondSubsystem := .secondQubit
  selectedRegime := .laboratory
  validity.validAt
    | .laboratoryPair, .laboratory => True
    | .horizonPair, .horizon => True
    | _, _ => False
  parentStatePreparedAt
    | .preparedTripartite, .laboratoryPair, .laboratory => True
    | .oldHoleState, .horizonPair, .horizon => True
    | _, _, _ => False
  jointStateReducedFromAt
    | .reducedLaboratoryPair, .preparedTripartite,
        .firstQubit, .secondQubit, .laboratory => True
    | .classicalMixture, .preparedTripartite,
        .firstQubit, .secondQubit, .laboratory => True
    | .reducedLaboratoryPairAC, .preparedTripartite,
        .firstQubit, .thirdQubit, .laboratory => True
    | .classicalMixtureAC, .preparedTripartite,
        .firstQubit, .thirdQubit, .laboratory => True
    | .reducedHorizonPair, .oldHoleState,
        .interiorMode, .earlyRadiation, .horizon => True
    | .reducedLateEarlyPair, .oldHoleState,
        .outgoingLateMode, .earlyRadiation, .horizon => True
    | .reducedLateInteriorPair, .oldHoleState,
        .outgoingLateMode, .interiorMode, .horizon => True
    | _, _, _, _, _ => False
  separableAt
    | .classicalMixture, .firstQubit, .secondQubit, .laboratory => True
    | .classicalMixtureAC, .firstQubit, .thirdQubit, .laboratory => True
    | _, _, _, _ => False
  classicallyCorrelatedAt
    | .classicalMixture, .firstQubit, .secondQubit, .laboratory => True
    | .classicalMixtureAC, .firstQubit, .thirdQubit, .laboratory => True
    | _, _, _, _ => False
  jointStatePureAt
    | .reducedLaboratoryPair, .laboratory => True
    | .reducedLateInteriorPair, .horizon => True
    | _, _ => False
  witnessCalibrationAt
    | .reducedLaboratoryPair, .firstQubit, .secondQubit, .laboratory => True
    | .reducedLaboratoryPairAC, .firstQubit, .thirdQubit, .laboratory =>
        True
    | .reducedHorizonPair, .interiorMode, .earlyRadiation, .horizon =>
        True
    | .reducedLateEarlyPair, .outgoingLateMode, .earlyRadiation, .horizon =>
        True
    | .reducedLateInteriorPair, .outgoingLateMode, .interiorMode, .horizon =>
        True
    | _, _, _, _ => False
  witnessValue := fun _ => 1
  firstMarginalEntropy := fun _ => 1

def physicalBipartiteEntanglementModel :=
  physicalBipartiteEntanglementContext.selectedModel

def physicalClassicalMixtureContext :
    BipartiteEntanglementContext
      PhysicalEntanglementDescription PhysicalEntanglementParent
        PhysicalEntanglementJoint PhysicalEntanglementSubsystem
          PhysicalEntanglementRegime :=
  { physicalBipartiteEntanglementContext with
      selectedJointState := .classicalMixture }

def physicalClassicalMixtureModel := physicalClassicalMixtureContext.selectedModel

def physicalParentWithoutReductionContext :
    BipartiteEntanglementContext
      PhysicalEntanglementDescription PhysicalEntanglementParent
        PhysicalEntanglementJoint PhysicalEntanglementSubsystem
          PhysicalEntanglementRegime :=
  { physicalBipartiteEntanglementContext with
      jointStateReducedFromAt
        | .reducedHorizonPair, .oldHoleState,
            .interiorMode, .earlyRadiation, .horizon => True
        | _, _, _, _, _ => False }

def physicalParentWithoutReductionModel :=
  physicalParentWithoutReductionContext.selectedModel

def horizonEntanglementControlContext :
    BipartiteEntanglementContext
      PhysicalEntanglementDescription PhysicalEntanglementParent
        PhysicalEntanglementJoint PhysicalEntanglementSubsystem
          PhysicalEntanglementRegime :=
  { physicalBipartiteEntanglementContext with
      selectedDescription := .horizonPair
      selectedParentState := .oldHoleState
      selectedJointState := .reducedHorizonPair
      selectedFirstSubsystem := .interiorMode
      selectedSecondSubsystem := .earlyRadiation
      selectedRegime := .horizon }

def horizonEntanglementControlModel :=
  horizonEntanglementControlContext.selectedModel

theorem
    bipartite_entanglement_distinguishes_parents_pairs_subsystems_and_separable_controls :
    physicalBipartiteEntanglementModel.firstSubsystem ≠
        physicalBipartiteEntanglementModel.secondSubsystem ∧
      physicalBipartiteEntanglementModel.parentState ≠
          horizonEntanglementControlModel.parentState ∧
        physicalBipartiteEntanglementModel.jointState ≠
            horizonEntanglementControlModel.jointState ∧
          physicalClassicalMixtureModel.PositiveEntanglementWitnessAt ∧
            physicalClassicalMixtureModel.ClassicallyCorrelatedAt ∧
              physicalClassicalMixtureModel.SeparableAt ∧
                ¬physicalClassicalMixtureModel.SeparableWitnessUpperBoundAt ∧
                  ¬physicalClassicalMixtureModel.EntangledAt ∧
                    physicalParentWithoutReductionModel.parentStatePreparedAt
                        .preparedTripartite .laboratoryPair .laboratory ∧
                      ¬physicalParentWithoutReductionModel.SelectedBipartiteSetupAt ∧
                        physicalBipartiteEntanglementContext.EstablishedBipartiteEntanglementAt
                            physicalBipartiteEntanglementModel ∧
                          horizonEntanglementControlContext.EstablishedBipartiteEntanglementAt
                              horizonEntanglementControlModel := by
  simp [physicalBipartiteEntanglementContext,
    physicalBipartiteEntanglementModel, physicalClassicalMixtureContext,
    physicalClassicalMixtureModel, physicalParentWithoutReductionContext,
    physicalParentWithoutReductionModel, horizonEntanglementControlContext,
    horizonEntanglementControlModel,
    BipartiteEntanglementModel.SelectedBipartiteSetupAt,
    BipartiteEntanglementModel.PositiveEntanglementWitnessAt,
    BipartiteEntanglementModel.ClassicallyCorrelatedAt,
    BipartiteEntanglementModel.SeparableAt,
    BipartiteEntanglementModel.SeparableWitnessUpperBoundAt,
    BipartiteEntanglementModel.EntangledAt,
    BipartiteEntanglementModel.NonvacuousBipartiteEntanglementAt,
    EstablishedBipartiteEntanglementAt,
    SelectedBipartiteEntanglementSemanticsAt, selectedModel, modelAt]

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalEntanglementSource where
  | coffmanKunduWootters2000
  | almheiriMarolfPolchinskiSully2012
deriving DecidableEq, Repr

inductive PhysicalEntanglementMechanism where
  | pureThreeQubitSquaredConcurrence
  | mixedThreeQubitConvexRoof
  | oldHoleStrongSubadditivity
deriving DecidableEq, Repr

inductive PhysicalEntanglementStateFamily where
  | bellPairWithProductSpectator
  | ghzCollectiveState
  | singleExcitationSaturatingState
  | mixedThreeQubitState
  | oldEvaporatingBlackHole
  | youngEvaporatingBlackHole
deriving DecidableEq, Repr

inductive PhysicalEntanglementScopeClaim where
  | pureThreeQubitTangleMonogamy
  | mixedThreeQubitConvexRoofMonogamy
  | permutationInvariantResidualThreeTangle
  | oldHoleConditionalPostulateIncompatibility
  | arbitraryQubitMonogamy
  | higherDimensionalSpinFlipMonogamy
  | entanglementFormationAdditiveMonogamy
  | mixedStateUsesUnmodifiedPureParentTangle
  | firewallResolution
  | novelExteriorDynamicsResolution
  | universalFirewallEstablished
  | uniquelySelectedPostulateFailure
  | youngHolePagePurification
  | rindlerHorizonOldHoleArgument
  | exteriorObserverNecessarilySeesFirewall
deriving DecidableEq, Repr

inductive PhysicalFirewallAlternative where
  | infallingFirewall
  | macroscopicExteriorDynamics
  | lossOfRadiationUnitarity
deriving DecidableEq, Repr

def physicalCKWACEntanglementContext :
    BipartiteEntanglementContext
      PhysicalEntanglementDescription PhysicalEntanglementParent
        PhysicalEntanglementJoint PhysicalEntanglementSubsystem
          PhysicalEntanglementRegime :=
  { physicalBipartiteEntanglementContext with
    selectedJointState := .reducedLaboratoryPairAC
    selectedSecondSubsystem := .thirdQubit }

def physicalCKWACEntanglementModel :=
  physicalCKWACEntanglementContext.selectedModel

def physicalCKWGHZABEntanglementContext :
    BipartiteEntanglementContext
      PhysicalEntanglementDescription PhysicalEntanglementParent
        PhysicalEntanglementJoint PhysicalEntanglementSubsystem
          PhysicalEntanglementRegime :=
  { physicalClassicalMixtureContext with
    witnessValue
      | .classicalMixture => 0
      | _ => 1 }

def physicalCKWGHZABEntanglementModel :=
  physicalCKWGHZABEntanglementContext.selectedModel

def physicalCKWGHZACEntanglementContext :
    BipartiteEntanglementContext
      PhysicalEntanglementDescription PhysicalEntanglementParent
        PhysicalEntanglementJoint PhysicalEntanglementSubsystem
          PhysicalEntanglementRegime :=
  { physicalCKWACEntanglementContext with
    selectedJointState := .classicalMixtureAC
    witnessValue
      | .classicalMixtureAC => 0
      | _ => 1 }

def physicalCKWGHZACEntanglementModel :=
  physicalCKWGHZACEntanglementContext.selectedModel

def physicalAMPSLateEarlyEntanglementContext :
    BipartiteEntanglementContext
      PhysicalEntanglementDescription PhysicalEntanglementParent
        PhysicalEntanglementJoint PhysicalEntanglementSubsystem
          PhysicalEntanglementRegime :=
  { physicalBipartiteEntanglementContext with
    selectedDescription := .horizonPair
    selectedParentState := .oldHoleState
    selectedJointState := .reducedLateEarlyPair
    selectedFirstSubsystem := .outgoingLateMode
    selectedSecondSubsystem := .earlyRadiation
    selectedRegime := .horizon }

def physicalAMPSLateEarlyEntanglementModel :=
  physicalAMPSLateEarlyEntanglementContext.selectedModel

def physicalAMPSLateInteriorEntanglementContext :
    BipartiteEntanglementContext
      PhysicalEntanglementDescription PhysicalEntanglementParent
        PhysicalEntanglementJoint PhysicalEntanglementSubsystem
          PhysicalEntanglementRegime :=
  { physicalAMPSLateEarlyEntanglementContext with
    selectedJointState := .reducedLateInteriorPair
    selectedSecondSubsystem := .interiorMode }

def physicalAMPSLateInteriorEntanglementModel :=
  physicalAMPSLateInteriorEntanglementContext.selectedModel

def physicalAMPSExcitedInteriorEntanglementContext :
    BipartiteEntanglementContext
      PhysicalEntanglementDescription PhysicalEntanglementParent
        PhysicalEntanglementJoint PhysicalEntanglementSubsystem
          PhysicalEntanglementRegime :=
  { physicalAMPSLateInteriorEntanglementContext with
    jointStatePureAt := fun _ _ => False }

def physicalAMPSExcitedInteriorEntanglementModel :=
  physicalAMPSExcitedInteriorEntanglementContext.selectedModel

structure PhysicalSourceEntanglementReadout where
  source : PhysicalEntanglementSource
  mechanism : PhysicalEntanglementMechanism
  stateFamily : PhysicalEntanglementStateFamily
  firstPairModel :
    BipartiteEntanglementModel
      PhysicalEntanglementDescription PhysicalEntanglementParent
        PhysicalEntanglementJoint PhysicalEntanglementSubsystem
          PhysicalEntanglementRegime
  secondPairModel :
    BipartiteEntanglementModel
      PhysicalEntanglementDescription PhysicalEntanglementParent
        PhysicalEntanglementJoint PhysicalEntanglementSubsystem
          PhysicalEntanglementRegime
  focusSubsystem : PhysicalEntanglementSubsystem
  firstPartnerSubsystem : PhysicalEntanglementSubsystem
  secondPartnerSubsystem : PhysicalEntanglementSubsystem
  parentQubitCount : Nat
  localSubsystemDimension : Nat
  pairABTangleValue : Real
  pairACTangleValue : Real
  pairABConcurrenceSquaredValue : Real
  pairACConcurrenceSquaredValue : Real
  focusParentTangleValue : Real
  residualThreeTangleValue : Real
  alternateFocusResidualValue : Real
  mixedConvexRoofMinimumValue : Real
  formationABValue : Real
  formationACValue : Real
  formationFocusParentValue : Real
  earlyRadiationEntropyValue : Real
  outgoingLateModeEntropyValue : Real
  earlyLateEntropyValue : Real
  lateInteriorEntropyValue : Real
  earlyLateInteriorEntropyValue : Real
  elapsedRadiationEntropyValue : Real
  remainingBlackHoleEntropyValue : Real
  parentStatePure : Bool
  parentTangleDefined : Bool
  spinFlipRestrictedToTwoQubits : Bool
  squaredConcurrenceRetained : Bool
  optimalPureDecompositionRetained : Bool
  twoQubitTangleConvexityImported : Bool
  arbitraryQubitInequalityEstablished : Bool
  higherDimensionalSpinFlipEstablished : Bool
  postulateOneUnitaryEvaporation : Bool
  postulateTwoExteriorSemiclassicalEvolution : Bool
  postulateThreeFiniteBlackHoleStateCounting : Bool
  postulateFourSmoothInfallingHorizon : Bool
  hawkingRadiationGloballyPure : Bool
  strongSubadditivityApplicable : Bool
  actualEarlyRadiationMeasurementPerformed : Bool
  possibleEarlyRadiationMeasurementSuffices : Bool
  highAngularMomentumMiningAssumed : Bool
  miningRecordIncludedInLateRadiation : Bool
  exteriorObserverNecessarilySeesFirewall : Bool

noncomputable section

def physicalCKWBellPairReadout : PhysicalSourceEntanglementReadout where
  source := .coffmanKunduWootters2000
  mechanism := .pureThreeQubitSquaredConcurrence
  stateFamily := .bellPairWithProductSpectator
  firstPairModel := physicalBipartiteEntanglementModel
  secondPairModel := physicalCKWACEntanglementModel
  focusSubsystem := .firstQubit
  firstPartnerSubsystem := .secondQubit
  secondPartnerSubsystem := .thirdQubit
  parentQubitCount := 3
  localSubsystemDimension := 2
  pairABTangleValue := 1
  pairACTangleValue := 0
  pairABConcurrenceSquaredValue := 1
  pairACConcurrenceSquaredValue := 0
  focusParentTangleValue := 1
  residualThreeTangleValue := 0
  alternateFocusResidualValue := 0
  mixedConvexRoofMinimumValue := 0
  formationABValue := 1
  formationACValue := 0
  formationFocusParentValue := 1
  earlyRadiationEntropyValue := 0
  outgoingLateModeEntropyValue := 0
  earlyLateEntropyValue := 0
  lateInteriorEntropyValue := 0
  earlyLateInteriorEntropyValue := 0
  elapsedRadiationEntropyValue := 0
  remainingBlackHoleEntropyValue := 0
  parentStatePure := true
  parentTangleDefined := true
  spinFlipRestrictedToTwoQubits := true
  squaredConcurrenceRetained := true
  optimalPureDecompositionRetained := false
  twoQubitTangleConvexityImported := false
  arbitraryQubitInequalityEstablished := false
  higherDimensionalSpinFlipEstablished := false
  postulateOneUnitaryEvaporation := false
  postulateTwoExteriorSemiclassicalEvolution := false
  postulateThreeFiniteBlackHoleStateCounting := false
  postulateFourSmoothInfallingHorizon := false
  hawkingRadiationGloballyPure := false
  strongSubadditivityApplicable := false
  actualEarlyRadiationMeasurementPerformed := false
  possibleEarlyRadiationMeasurementSuffices := false
  highAngularMomentumMiningAssumed := false
  miningRecordIncludedInLateRadiation := false
  exteriorObserverNecessarilySeesFirewall := false

def physicalCKWGHZReadout : PhysicalSourceEntanglementReadout :=
  { physicalCKWBellPairReadout with
    stateFamily := .ghzCollectiveState
    firstPairModel := physicalCKWGHZABEntanglementModel
    secondPairModel := physicalCKWGHZACEntanglementModel
    pairABTangleValue := 0
    pairABConcurrenceSquaredValue := 0
    residualThreeTangleValue := 1
    alternateFocusResidualValue := 1
    formationABValue := 0
    formationFocusParentValue := 1 }

def physicalCKWSingleExcitationReadout : PhysicalSourceEntanglementReadout :=
  { physicalCKWBellPairReadout with
    stateFamily := .singleExcitationSaturatingState
    pairABTangleValue := (4 / 9 : Real)
    pairACTangleValue := (4 / 9 : Real)
    pairABConcurrenceSquaredValue := (4 / 9 : Real)
    pairACConcurrenceSquaredValue := (4 / 9 : Real)
    focusParentTangleValue := (8 / 9 : Real) }

def physicalCKWFormationCounterexampleReadout :
    PhysicalSourceEntanglementReadout :=
  { physicalCKWSingleExcitationReadout with
    pairABTangleValue := (1 / 2 : Real)
    pairACTangleValue := (1 / 2 : Real)
    pairABConcurrenceSquaredValue := (1 / 2 : Real)
    pairACConcurrenceSquaredValue := (1 / 2 : Real)
    focusParentTangleValue := 1
    formationABValue := (601 / 1000 : Real)
    formationACValue := (601 / 1000 : Real)
    formationFocusParentValue := 1 }

def physicalCKWMixedConvexRoofReadout : PhysicalSourceEntanglementReadout :=
  { physicalCKWBellPairReadout with
    mechanism := .mixedThreeQubitConvexRoof
    stateFamily := .mixedThreeQubitState
    pairABTangleValue := (1 / 4 : Real)
    pairACTangleValue := (1 / 4 : Real)
    pairABConcurrenceSquaredValue := (1 / 4 : Real)
    pairACConcurrenceSquaredValue := (1 / 4 : Real)
    mixedConvexRoofMinimumValue := 1
    parentStatePure := false
    parentTangleDefined := false
    optimalPureDecompositionRetained := true
    twoQubitTangleConvexityImported := true }

def physicalAMPSOldHoleReadout : PhysicalSourceEntanglementReadout :=
  { physicalCKWBellPairReadout with
    source := .almheiriMarolfPolchinskiSully2012
    mechanism := .oldHoleStrongSubadditivity
    stateFamily := .oldEvaporatingBlackHole
    firstPairModel := physicalAMPSLateEarlyEntanglementModel
    secondPairModel := physicalAMPSLateInteriorEntanglementModel
    focusSubsystem := .outgoingLateMode
    firstPartnerSubsystem := .earlyRadiation
    secondPartnerSubsystem := .interiorMode
    parentQubitCount := 0
    pairABTangleValue := 0
    pairABConcurrenceSquaredValue := 0
    focusParentTangleValue := 0
    earlyRadiationEntropyValue := 2
    outgoingLateModeEntropyValue := 1
    earlyLateEntropyValue := 1
    lateInteriorEntropyValue := 0
    earlyLateInteriorEntropyValue := 2
    elapsedRadiationEntropyValue := 3
    remainingBlackHoleEntropyValue := 2
    parentStatePure := false
    parentTangleDefined := false
    spinFlipRestrictedToTwoQubits := false
    squaredConcurrenceRetained := false
    postulateOneUnitaryEvaporation := true
    postulateTwoExteriorSemiclassicalEvolution := true
    postulateThreeFiniteBlackHoleStateCounting := true
    postulateFourSmoothInfallingHorizon := true
    hawkingRadiationGloballyPure := true
    strongSubadditivityApplicable := true
    possibleEarlyRadiationMeasurementSuffices := true }

def physicalAMPSNoDramaAbandonedReadout : PhysicalSourceEntanglementReadout :=
  { physicalAMPSOldHoleReadout with
    secondPairModel := physicalAMPSExcitedInteriorEntanglementModel
    lateInteriorEntropyValue := 2
    postulateFourSmoothInfallingHorizon := false }

def physicalAMPSUnitarityAbandonedReadout : PhysicalSourceEntanglementReadout :=
  { physicalAMPSOldHoleReadout with
    earlyLateEntropyValue := 3
    postulateOneUnitaryEvaporation := false
    hawkingRadiationGloballyPure := false }

def physicalAMPSYoungHoleReadout : PhysicalSourceEntanglementReadout :=
  { physicalAMPSOldHoleReadout with
    stateFamily := .youngEvaporatingBlackHole
    earlyLateEntropyValue := 3
    elapsedRadiationEntropyValue := 1 }

def PhysicalCKWPureThreeQubitTangleAt
    (readout : PhysicalSourceEntanglementReadout) : Prop :=
  readout.source = .coffmanKunduWootters2000 ∧
    readout.mechanism = .pureThreeQubitSquaredConcurrence ∧
      readout.parentQubitCount = 3 ∧
        readout.localSubsystemDimension = 2 ∧
          readout.parentStatePure = true ∧
            readout.parentTangleDefined = true ∧
              readout.spinFlipRestrictedToTwoQubits = true ∧
                readout.squaredConcurrenceRetained = true ∧
                  readout.firstPairModel.SelectedBipartiteSetupAt ∧
                    readout.secondPairModel.SelectedBipartiteSetupAt ∧
                      readout.firstPairModel.parentState =
                          readout.secondPairModel.parentState ∧
                        readout.firstPairModel.firstSubsystem =
                            readout.focusSubsystem ∧
                          readout.firstPairModel.secondSubsystem =
                              readout.firstPartnerSubsystem ∧
                            readout.secondPairModel.firstSubsystem =
                                readout.focusSubsystem ∧
                              readout.secondPairModel.secondSubsystem =
                                  readout.secondPartnerSubsystem ∧
                                readout.firstPartnerSubsystem ≠
                                    readout.secondPartnerSubsystem ∧
                                  readout.pairABTangleValue =
                                      readout.pairABConcurrenceSquaredValue ∧
                                    readout.pairACTangleValue =
                                        readout.pairACConcurrenceSquaredValue ∧
                                      0 ≤ readout.residualThreeTangleValue ∧
                                        readout.focusParentTangleValue =
                                            readout.pairABTangleValue +
                                              readout.pairACTangleValue +
                                                readout.residualThreeTangleValue ∧
                                          readout.alternateFocusResidualValue =
                                              readout.residualThreeTangleValue ∧
                                            readout.arbitraryQubitInequalityEstablished =
                                                false ∧
                                              readout.higherDimensionalSpinFlipEstablished =
                                                false

def PhysicalCKWMixedConvexRoofTangleAt
    (readout : PhysicalSourceEntanglementReadout) : Prop :=
  readout.source = .coffmanKunduWootters2000 ∧
    readout.mechanism = .mixedThreeQubitConvexRoof ∧
      readout.stateFamily = .mixedThreeQubitState ∧
        readout.parentQubitCount = 3 ∧
          readout.localSubsystemDimension = 2 ∧
            readout.parentStatePure = false ∧
              readout.parentTangleDefined = false ∧
                readout.optimalPureDecompositionRetained = true ∧
                  readout.twoQubitTangleConvexityImported = true ∧
                    readout.firstPairModel.SelectedBipartiteSetupAt ∧
                      readout.secondPairModel.SelectedBipartiteSetupAt ∧
                        readout.pairABTangleValue =
                            readout.pairABConcurrenceSquaredValue ∧
                          readout.pairACTangleValue =
                              readout.pairACConcurrenceSquaredValue ∧
                            readout.pairABTangleValue +
                                readout.pairACTangleValue ≤
                                  readout.mixedConvexRoofMinimumValue

def PhysicalAMPSOldHolePagePurificationAt
    (readout : PhysicalSourceEntanglementReadout) : Prop :=
  readout.source = .almheiriMarolfPolchinskiSully2012 ∧
    readout.mechanism = .oldHoleStrongSubadditivity ∧
      readout.stateFamily = .oldEvaporatingBlackHole ∧
        readout.remainingBlackHoleEntropyValue <
            readout.elapsedRadiationEntropyValue ∧
          readout.postulateOneUnitaryEvaporation = true ∧
            readout.hawkingRadiationGloballyPure = true ∧
              readout.firstPairModel.SelectedBipartiteSetupAt ∧
                readout.firstPairModel.firstSubsystem =
                    .outgoingLateMode ∧
                  readout.firstPairModel.secondSubsystem =
                      .earlyRadiation ∧
                    readout.firstPairModel.firstSubsystem ≠
                        readout.firstPairModel.secondSubsystem ∧
                      readout.earlyLateEntropyValue <
                          readout.earlyRadiationEntropyValue

def PhysicalAMPSSmoothHorizonVacuumAt
    (readout : PhysicalSourceEntanglementReadout) : Prop :=
  readout.source = .almheiriMarolfPolchinskiSully2012 ∧
    readout.postulateFourSmoothInfallingHorizon = true ∧
      readout.secondPairModel.SelectedBipartiteSetupAt ∧
        readout.secondPairModel.firstSubsystem =
            .outgoingLateMode ∧
          readout.secondPairModel.secondSubsystem =
              .interiorMode ∧
            readout.secondPairModel.firstSubsystem ≠
                readout.secondPairModel.secondSubsystem ∧
              readout.secondPairModel.PureJointStateAt ∧
                readout.lateInteriorEntropyValue = 0 ∧
                  readout.earlyLateInteriorEntropyValue =
                      readout.earlyRadiationEntropyValue

def PhysicalAMPSStrongSubadditivityAt
    (readout : PhysicalSourceEntanglementReadout) : Prop :=
  readout.strongSubadditivityApplicable = true ∧
    readout.lateInteriorEntropyValue +
        readout.earlyLateEntropyValue ≥
      readout.outgoingLateModeEntropyValue +
        readout.earlyLateInteriorEntropyValue

def PhysicalAMPSConditionalIncompatibilityAt
    (readout : PhysicalSourceEntanglementReadout) : Prop :=
  PhysicalAMPSOldHolePagePurificationAt readout ∧
    PhysicalAMPSSmoothHorizonVacuumAt readout ∧
      readout.postulateTwoExteriorSemiclassicalEvolution = true ∧
        0 < readout.outgoingLateModeEntropyValue ∧
          PhysicalAMPSStrongSubadditivityAt readout

def physicalCKWEqualPartnersControl :=
  { physicalCKWSingleExcitationReadout with
    secondPartnerSubsystem := .secondQubit }

def physicalCKWParentMarginalMismatchControl :=
  { physicalCKWSingleExcitationReadout with
    secondPairModel := physicalAMPSLateInteriorEntanglementModel }

def physicalCKWConcurrenceSquareErasedControl :=
  { physicalCKWSingleExcitationReadout with
    pairABConcurrenceSquaredValue := (2 / 3 : Real) }

def physicalCKWExcessPairwiseTangleControl :=
  { physicalCKWSingleExcitationReadout with
    focusParentTangleValue := (7 / 9 : Real) }

def physicalCKWNegativeResidualControl :=
  { physicalCKWSingleExcitationReadout with
    residualThreeTangleValue := -1
    alternateFocusResidualValue := -1 }

def physicalCKWResidualPermutationBrokenControl :=
  { physicalCKWGHZReadout with alternateFocusResidualValue := 0 }

def physicalCKWMixedPureParentConflationControl :=
  { physicalCKWMixedConvexRoofReadout with parentTangleDefined := true }

def physicalCKWMixedConvexityErasedControl :=
  { physicalCKWMixedConvexRoofReadout with
    twoQubitTangleConvexityImported := false }

def physicalCKWMixedOptimalDecompositionErasedControl :=
  { physicalCKWMixedConvexRoofReadout with
    optimalPureDecompositionRetained := false }

def physicalCKWUniversalQubitConjectureClaimedControl :=
  { physicalCKWSingleExcitationReadout with
    arbitraryQubitInequalityEstablished := true }

def physicalCKWHigherDimensionalSpinFlipClaimedControl :=
  { physicalCKWSingleExcitationReadout with
    higherDimensionalSpinFlipEstablished := true }

def physicalAMPSYoungHolePurificationClaimedControl :=
  physicalAMPSYoungHoleReadout

def physicalAMPSEarlyLateRolesConflatedControl :=
  { physicalAMPSOldHoleReadout with
    firstPairModel := physicalAMPSLateInteriorEntanglementModel }

def physicalAMPSInteriorPartnerErasedControl :=
  { physicalAMPSOldHoleReadout with
    secondPairModel := physicalAMPSLateEarlyEntanglementModel }

def physicalAMPSLateThermalEntropyErasedControl :=
  { physicalAMPSOldHoleReadout with outgoingLateModeEntropyValue := 0 }

def physicalAMPSSSAApplicabilityErasedControl :=
  { physicalAMPSOldHoleReadout with strongSubadditivityApplicable := false }

def physicalAMPSActualMeasurementRequiredControl :=
  { physicalAMPSOldHoleReadout with
    actualEarlyRadiationMeasurementPerformed := true
    possibleEarlyRadiationMeasurementSuffices := false }

def physicalAMPSMiningRecordErasedControl :=
  { physicalAMPSOldHoleReadout with
    highAngularMomentumMiningAssumed := true
    miningRecordIncludedInLateRadiation := false }

def physicalAMPSQualifiedMiningReadout :=
  { physicalAMPSOldHoleReadout with
    highAngularMomentumMiningAssumed := true
    miningRecordIncludedInLateRadiation := true }

def physicalEntanglementPossibility :
    PossibilityStatusContext
      PhysicalEntanglementScopeClaim PhysicalEntanglementSource where
  consideredPossibleAt
    | .arbitraryQubitMonogamy, .coffmanKunduWootters2000 => True
    | .higherDimensionalSpinFlipMonogamy,
        .coffmanKunduWootters2000 => True
    | .firewallResolution,
        .almheiriMarolfPolchinskiSully2012 => True
    | .novelExteriorDynamicsResolution,
        .almheiriMarolfPolchinskiSully2012 => True
    | _, _ => False

def physicalEntanglementEstablishment :
    EstablishmentStatusContext
      PhysicalEntanglementScopeClaim PhysicalEntanglementSource where
  establishedAt
    | .pureThreeQubitTangleMonogamy,
        .coffmanKunduWootters2000 => True
    | .mixedThreeQubitConvexRoofMonogamy,
        .coffmanKunduWootters2000 => True
    | .permutationInvariantResidualThreeTangle,
        .coffmanKunduWootters2000 => True
    | .oldHoleConditionalPostulateIncompatibility,
        .almheiriMarolfPolchinskiSully2012 => True
    | _, _ => False

def physicalFirewallAlternativeSelection :
    AlternativeSelectionStatusContext
      PhysicalFirewallAlternative PhysicalEntanglementSource where
  proposedAt
    | .infallingFirewall,
        .almheiriMarolfPolchinskiSully2012 => True
    | .macroscopicExteriorDynamics,
        .almheiriMarolfPolchinskiSully2012 => True
    | .lossOfRadiationUnitarity,
        .almheiriMarolfPolchinskiSully2012 => True
    | _, _ => False
  alternativesDistinctAt := fun left right source =>
    left ≠ right ∧ source = .almheiriMarolfPolchinskiSully2012
  uniquelySelectedAt := fun _ _ => False

theorem physical_ckw_bell_pair_with_spectator_is_nonvacuous :
    PhysicalCKWPureThreeQubitTangleAt physicalCKWBellPairReadout ∧
      physicalCKWBellPairReadout.pairABTangleValue = 1 ∧
        physicalCKWBellPairReadout.pairACTangleValue = 0 ∧
          physicalCKWBellPairReadout.residualThreeTangleValue = 0 := by
  norm_num [PhysicalCKWPureThreeQubitTangleAt, physicalCKWBellPairReadout,
    physicalBipartiteEntanglementModel, physicalCKWACEntanglementModel,
    physicalCKWACEntanglementContext, physicalBipartiteEntanglementContext,
    BipartiteEntanglementModel.SelectedBipartiteSetupAt,
    selectedModel, modelAt]
  all_goals simp

theorem physical_ckw_ghz_collective_tangle_is_nonvacuous :
    PhysicalCKWPureThreeQubitTangleAt physicalCKWGHZReadout ∧
      physicalCKWGHZReadout.pairABTangleValue = 0 ∧
        physicalCKWGHZReadout.pairACTangleValue = 0 ∧
          physicalCKWGHZReadout.residualThreeTangleValue = 1 := by
  norm_num [PhysicalCKWPureThreeQubitTangleAt, physicalCKWGHZReadout,
    physicalCKWBellPairReadout, physicalCKWGHZABEntanglementModel,
    physicalCKWGHZABEntanglementContext,
    physicalCKWGHZACEntanglementModel,
    physicalCKWGHZACEntanglementContext,
    physicalClassicalMixtureContext, physicalCKWACEntanglementContext,
    physicalBipartiteEntanglementContext,
    BipartiteEntanglementModel.SelectedBipartiteSetupAt,
    selectedModel, modelAt]
  all_goals simp

theorem physical_ckw_single_excitation_saturation_is_nonvacuous :
    PhysicalCKWPureThreeQubitTangleAt
        physicalCKWSingleExcitationReadout ∧
      physicalCKWSingleExcitationReadout.pairABTangleValue =
          (4 / 9 : Real) ∧
        physicalCKWSingleExcitationReadout.pairACTangleValue =
            (4 / 9 : Real) ∧
          physicalCKWSingleExcitationReadout.focusParentTangleValue =
              (8 / 9 : Real) ∧
            physicalCKWSingleExcitationReadout.residualThreeTangleValue =
              0 := by
  norm_num [PhysicalCKWPureThreeQubitTangleAt,
    physicalCKWSingleExcitationReadout, physicalCKWBellPairReadout,
    physicalBipartiteEntanglementModel, physicalCKWACEntanglementModel,
    physicalCKWACEntanglementContext, physicalBipartiteEntanglementContext,
    BipartiteEntanglementModel.SelectedBipartiteSetupAt,
    selectedModel, modelAt]
  all_goals simp

theorem physical_ckw_mixed_convex_roof_is_nonvacuous :
    PhysicalCKWMixedConvexRoofTangleAt
        physicalCKWMixedConvexRoofReadout ∧
      physicalCKWMixedConvexRoofReadout.parentStatePure = false ∧
        physicalCKWMixedConvexRoofReadout.parentTangleDefined = false ∧
          physicalCKWMixedConvexRoofReadout.mixedConvexRoofMinimumValue =
            1 := by
  norm_num [PhysicalCKWMixedConvexRoofTangleAt,
    physicalCKWMixedConvexRoofReadout, physicalCKWBellPairReadout,
    physicalBipartiteEntanglementModel, physicalCKWACEntanglementModel,
    physicalCKWACEntanglementContext, physicalBipartiteEntanglementContext,
    BipartiteEntanglementModel.SelectedBipartiteSetupAt,
    selectedModel, modelAt]
  all_goals simp

theorem physical_amps_old_hole_page_purification_is_nonvacuous :
    PhysicalAMPSOldHolePagePurificationAt physicalAMPSOldHoleReadout ∧
      physicalAMPSOldHoleReadout.earlyLateEntropyValue <
        physicalAMPSOldHoleReadout.earlyRadiationEntropyValue := by
  norm_num [PhysicalAMPSOldHolePagePurificationAt,
    physicalAMPSOldHoleReadout, physicalCKWBellPairReadout,
    physicalAMPSLateEarlyEntanglementModel,
    physicalAMPSLateEarlyEntanglementContext,
    physicalBipartiteEntanglementContext,
    BipartiteEntanglementModel.SelectedBipartiteSetupAt,
    selectedModel, modelAt]
  all_goals simp

theorem physical_amps_smooth_horizon_vacuum_is_nonvacuous :
    PhysicalAMPSSmoothHorizonVacuumAt physicalAMPSOldHoleReadout ∧
      physicalAMPSOldHoleReadout.lateInteriorEntropyValue = 0 ∧
        physicalAMPSOldHoleReadout.earlyLateInteriorEntropyValue =
          physicalAMPSOldHoleReadout.earlyRadiationEntropyValue := by
  norm_num [PhysicalAMPSSmoothHorizonVacuumAt,
    physicalAMPSOldHoleReadout, physicalCKWBellPairReadout,
    physicalAMPSLateInteriorEntanglementModel,
    physicalAMPSLateInteriorEntanglementContext,
    physicalAMPSLateEarlyEntanglementContext,
    physicalBipartiteEntanglementContext,
    BipartiteEntanglementModel.SelectedBipartiteSetupAt,
    BipartiteEntanglementModel.PureJointStateAt,
    selectedModel, modelAt]
  all_goals simp

theorem ckw_pure_tangle_requires_three_distinct_qubit_roles :
    PhysicalCKWPureThreeQubitTangleAt
        physicalCKWSingleExcitationReadout ∧
      ¬PhysicalCKWPureThreeQubitTangleAt
        physicalCKWEqualPartnersControl ∧
        ¬PhysicalCKWPureThreeQubitTangleAt
          physicalCKWParentMarginalMismatchControl := by
  constructor
  · exact physical_ckw_single_excitation_saturation_is_nonvacuous.1
  · norm_num [PhysicalCKWPureThreeQubitTangleAt,
      physicalCKWEqualPartnersControl,
      physicalCKWParentMarginalMismatchControl,
      physicalCKWSingleExcitationReadout, physicalCKWBellPairReadout,
      physicalAMPSLateInteriorEntanglementModel,
      physicalAMPSLateInteriorEntanglementContext,
      physicalAMPSLateEarlyEntanglementContext,
      physicalBipartiteEntanglementModel, physicalCKWACEntanglementModel,
      physicalCKWACEntanglementContext,
      physicalBipartiteEntanglementContext,
      BipartiteEntanglementModel.SelectedBipartiteSetupAt,
      selectedModel, modelAt]
    all_goals simp_all

theorem ckw_tangle_retains_squared_concurrence_not_concurrence :
    physicalCKWSingleExcitationReadout.pairABTangleValue =
        (4 / 9 : Real) ∧
      physicalCKWSingleExcitationReadout.pairABConcurrenceSquaredValue =
          (4 / 9 : Real) ∧
        ¬PhysicalCKWPureThreeQubitTangleAt
          physicalCKWConcurrenceSquareErasedControl := by
  norm_num [PhysicalCKWPureThreeQubitTangleAt,
    physicalCKWConcurrenceSquareErasedControl,
    physicalCKWSingleExcitationReadout, physicalCKWBellPairReadout,
    physicalBipartiteEntanglementModel, physicalCKWACEntanglementModel,
    physicalCKWACEntanglementContext,
    physicalBipartiteEntanglementContext,
    BipartiteEntanglementModel.SelectedBipartiteSetupAt,
    selectedModel, modelAt]

theorem ckw_ghz_pairs_are_classical_separable_not_pairwise_entangled :
    physicalCKWGHZReadout.firstPairModel.ClassicallyCorrelatedAt ∧
      physicalCKWGHZReadout.secondPairModel.ClassicallyCorrelatedAt ∧
        physicalCKWGHZReadout.firstPairModel.SeparableAt ∧
          physicalCKWGHZReadout.secondPairModel.SeparableAt ∧
            ¬physicalCKWGHZReadout.firstPairModel.EntangledAt ∧
              physicalCKWGHZReadout.residualThreeTangleValue = 1 := by
  norm_num [physicalCKWGHZReadout, physicalCKWBellPairReadout,
    physicalCKWGHZABEntanglementModel,
    physicalCKWGHZABEntanglementContext,
    physicalCKWGHZACEntanglementModel,
    physicalCKWGHZACEntanglementContext,
    physicalClassicalMixtureContext, physicalCKWACEntanglementContext,
    physicalBipartiteEntanglementContext,
    BipartiteEntanglementModel.ClassicallyCorrelatedAt,
    BipartiteEntanglementModel.SeparableAt,
    BipartiteEntanglementModel.EntangledAt,
    selectedModel, modelAt]

theorem ckw_residual_tangle_must_be_nonnegative_and_focus_invariant :
    physicalCKWGHZReadout.residualThreeTangleValue =
        physicalCKWGHZReadout.alternateFocusResidualValue ∧
      ¬PhysicalCKWPureThreeQubitTangleAt
        physicalCKWNegativeResidualControl ∧
        ¬PhysicalCKWPureThreeQubitTangleAt
          physicalCKWResidualPermutationBrokenControl := by
  norm_num [PhysicalCKWPureThreeQubitTangleAt,
    physicalCKWNegativeResidualControl,
    physicalCKWResidualPermutationBrokenControl,
    physicalCKWSingleExcitationReadout, physicalCKWGHZReadout,
    physicalCKWBellPairReadout, physicalCKWGHZABEntanglementModel,
    physicalCKWGHZABEntanglementContext,
    physicalCKWGHZACEntanglementModel,
    physicalCKWGHZACEntanglementContext,
    physicalClassicalMixtureContext, physicalCKWACEntanglementModel,
    physicalCKWACEntanglementContext, physicalBipartiteEntanglementModel,
    physicalBipartiteEntanglementContext,
    BipartiteEntanglementModel.SelectedBipartiteSetupAt,
    selectedModel, modelAt]

theorem ckw_single_excitation_exhausts_parent_tangle_without_residual :
    physicalCKWSingleExcitationReadout.pairABTangleValue +
          physicalCKWSingleExcitationReadout.pairACTangleValue =
        physicalCKWSingleExcitationReadout.focusParentTangleValue ∧
      physicalCKWSingleExcitationReadout.residualThreeTangleValue = 0 ∧
        ¬PhysicalCKWPureThreeQubitTangleAt
          physicalCKWExcessPairwiseTangleControl := by
  norm_num [PhysicalCKWPureThreeQubitTangleAt,
    physicalCKWExcessPairwiseTangleControl,
    physicalCKWSingleExcitationReadout, physicalCKWBellPairReadout,
    physicalBipartiteEntanglementModel, physicalCKWACEntanglementModel,
    physicalCKWACEntanglementContext, physicalBipartiteEntanglementContext,
    BipartiteEntanglementModel.SelectedBipartiteSetupAt,
    selectedModel, modelAt]

theorem ckw_mixed_monogamy_needs_convex_roof_and_pair_tangle_convexity :
    PhysicalCKWMixedConvexRoofTangleAt
        physicalCKWMixedConvexRoofReadout ∧
      ¬PhysicalCKWMixedConvexRoofTangleAt
        physicalCKWMixedPureParentConflationControl ∧
        ¬PhysicalCKWMixedConvexRoofTangleAt
          physicalCKWMixedConvexityErasedControl ∧
          ¬PhysicalCKWMixedConvexRoofTangleAt
            physicalCKWMixedOptimalDecompositionErasedControl := by
  constructor
  · exact physical_ckw_mixed_convex_roof_is_nonvacuous.1
  · norm_num [PhysicalCKWMixedConvexRoofTangleAt,
      physicalCKWMixedPureParentConflationControl,
      physicalCKWMixedConvexityErasedControl,
      physicalCKWMixedOptimalDecompositionErasedControl,
      physicalCKWMixedConvexRoofReadout, physicalCKWBellPairReadout,
      physicalBipartiteEntanglementModel, physicalCKWACEntanglementModel,
      physicalCKWACEntanglementContext,
      physicalBipartiteEntanglementContext,
      BipartiteEntanglementModel.SelectedBipartiteSetupAt,
      selectedModel, modelAt]

theorem ckw_entanglement_of_formation_fails_the_tangle_sharing_bound :
    physicalCKWFormationCounterexampleReadout.pairABTangleValue +
          physicalCKWFormationCounterexampleReadout.pairACTangleValue =
        physicalCKWFormationCounterexampleReadout.focusParentTangleValue ∧
      physicalCKWFormationCounterexampleReadout.formationFocusParentValue <
        physicalCKWFormationCounterexampleReadout.formationABValue +
          physicalCKWFormationCounterexampleReadout.formationACValue := by
  norm_num [physicalCKWFormationCounterexampleReadout,
    physicalCKWSingleExcitationReadout, physicalCKWBellPairReadout]

theorem ckw_arbitrary_qubit_conjecture_and_higher_dimensions_stay_open :
    physicalEntanglementPossibility.TentativeAt
        physicalEntanglementEstablishment
        .arbitraryQubitMonogamy .coffmanKunduWootters2000 ∧
      physicalEntanglementPossibility.TentativeAt
          physicalEntanglementEstablishment
          .higherDimensionalSpinFlipMonogamy
            .coffmanKunduWootters2000 ∧
        ¬PhysicalCKWPureThreeQubitTangleAt
          physicalCKWUniversalQubitConjectureClaimedControl ∧
          ¬PhysicalCKWPureThreeQubitTangleAt
            physicalCKWHigherDimensionalSpinFlipClaimedControl := by
  norm_num [PossibilityStatusContext.TentativeAt,
    physicalEntanglementPossibility, physicalEntanglementEstablishment,
    PhysicalCKWPureThreeQubitTangleAt,
    physicalCKWUniversalQubitConjectureClaimedControl,
    physicalCKWHigherDimensionalSpinFlipClaimedControl,
    physicalCKWSingleExcitationReadout, physicalCKWBellPairReadout,
    physicalBipartiteEntanglementModel, physicalCKWACEntanglementModel,
    physicalCKWACEntanglementContext,
    physicalBipartiteEntanglementContext,
    BipartiteEntanglementModel.SelectedBipartiteSetupAt,
    selectedModel, modelAt]

theorem amps_old_hole_requires_distinct_early_radiation_and_late_mode :
    PhysicalAMPSOldHolePagePurificationAt physicalAMPSOldHoleReadout ∧
      physicalAMPSOldHoleReadout.firstPairModel.firstSubsystem ≠
          physicalAMPSOldHoleReadout.firstPairModel.secondSubsystem ∧
        ¬PhysicalAMPSOldHolePagePurificationAt
          physicalAMPSEarlyLateRolesConflatedControl ∧
          ¬PhysicalAMPSOldHolePagePurificationAt
            physicalAMPSYoungHolePurificationClaimedControl := by
  constructor
  · exact physical_amps_old_hole_page_purification_is_nonvacuous.1
  · norm_num [PhysicalAMPSOldHolePagePurificationAt,
      physicalAMPSEarlyLateRolesConflatedControl,
      physicalAMPSYoungHolePurificationClaimedControl,
      physicalAMPSYoungHoleReadout, physicalAMPSOldHoleReadout,
      physicalCKWBellPairReadout,
      physicalAMPSLateEarlyEntanglementModel,
      physicalAMPSLateEarlyEntanglementContext,
      physicalAMPSLateInteriorEntanglementModel,
      physicalAMPSLateInteriorEntanglementContext,
      physicalBipartiteEntanglementContext,
      BipartiteEntanglementModel.SelectedBipartiteSetupAt,
      selectedModel, modelAt]
    all_goals simp_all

theorem amps_no_drama_requires_a_pure_late_mode_interior_pair :
    PhysicalAMPSSmoothHorizonVacuumAt physicalAMPSOldHoleReadout ∧
      ¬PhysicalAMPSSmoothHorizonVacuumAt
          physicalAMPSInteriorPartnerErasedControl ∧
        ¬PhysicalAMPSSmoothHorizonVacuumAt
          physicalAMPSNoDramaAbandonedReadout := by
  constructor
  · exact physical_amps_smooth_horizon_vacuum_is_nonvacuous.1
  · norm_num [PhysicalAMPSSmoothHorizonVacuumAt,
      physicalAMPSInteriorPartnerErasedControl,
      physicalAMPSNoDramaAbandonedReadout, physicalAMPSOldHoleReadout,
      physicalCKWBellPairReadout,
      physicalAMPSLateEarlyEntanglementModel,
      physicalAMPSLateEarlyEntanglementContext,
      physicalAMPSLateInteriorEntanglementModel,
      physicalAMPSLateInteriorEntanglementContext,
      physicalAMPSExcitedInteriorEntanglementModel,
      physicalAMPSExcitedInteriorEntanglementContext,
      physicalBipartiteEntanglementContext,
      BipartiteEntanglementModel.SelectedBipartiteSetupAt,
      BipartiteEntanglementModel.PureJointStateAt,
      selectedModel, modelAt]

theorem amps_old_hole_vacuum_and_purification_violate_strong_subadditivity :
    PhysicalAMPSOldHolePagePurificationAt physicalAMPSOldHoleReadout ∧
      PhysicalAMPSSmoothHorizonVacuumAt physicalAMPSOldHoleReadout ∧
        physicalAMPSOldHoleReadout.strongSubadditivityApplicable = true ∧
          ¬PhysicalAMPSStrongSubadditivityAt physicalAMPSOldHoleReadout := by
  exact ⟨physical_amps_old_hole_page_purification_is_nonvacuous.1,
    physical_amps_smooth_horizon_vacuum_is_nonvacuous.1, by
      norm_num [physicalAMPSOldHoleReadout, physicalCKWBellPairReadout],
    by
      norm_num [PhysicalAMPSStrongSubadditivityAt,
        physicalAMPSOldHoleReadout, physicalCKWBellPairReadout]⟩

theorem amps_strong_subadditivity_makes_old_hole_postulates_incompatible
    (readout : PhysicalSourceEntanglementReadout)
    (incompatible : PhysicalAMPSConditionalIncompatibilityAt readout) :
    False := by
  rcases incompatible with ⟨oldHole, smooth, _, positiveLate, _, subadditivity⟩
  have decreasing := oldHole.2.2.2.2.2.2.2.2.2.2
  have purePair := smooth.2.2.2.2.2.2.2.1
  have separated := smooth.2.2.2.2.2.2.2.2
  linarith

theorem physical_amps_abandoning_no_drama_preserves_unitary_purification :
    PhysicalAMPSOldHolePagePurificationAt
        physicalAMPSNoDramaAbandonedReadout ∧
      PhysicalAMPSStrongSubadditivityAt
        physicalAMPSNoDramaAbandonedReadout ∧
        physicalAMPSNoDramaAbandonedReadout.postulateOneUnitaryEvaporation =
            true ∧
          physicalAMPSNoDramaAbandonedReadout.postulateFourSmoothInfallingHorizon =
            false := by
  norm_num [PhysicalAMPSOldHolePagePurificationAt,
    PhysicalAMPSStrongSubadditivityAt, physicalAMPSNoDramaAbandonedReadout,
    physicalAMPSOldHoleReadout, physicalCKWBellPairReadout,
    physicalAMPSLateEarlyEntanglementModel,
    physicalAMPSLateEarlyEntanglementContext,
    physicalBipartiteEntanglementContext,
    BipartiteEntanglementModel.SelectedBipartiteSetupAt,
    selectedModel, modelAt]
  all_goals simp

theorem physical_amps_abandoning_unitarity_preserves_smooth_horizon :
    PhysicalAMPSSmoothHorizonVacuumAt
        physicalAMPSUnitarityAbandonedReadout ∧
      PhysicalAMPSStrongSubadditivityAt
        physicalAMPSUnitarityAbandonedReadout ∧
        physicalAMPSUnitarityAbandonedReadout.postulateOneUnitaryEvaporation =
            false ∧
          physicalAMPSUnitarityAbandonedReadout.postulateFourSmoothInfallingHorizon =
            true := by
  norm_num [PhysicalAMPSSmoothHorizonVacuumAt,
    PhysicalAMPSStrongSubadditivityAt, physicalAMPSUnitarityAbandonedReadout,
    physicalAMPSOldHoleReadout, physicalCKWBellPairReadout,
    physicalAMPSLateInteriorEntanglementModel,
    physicalAMPSLateInteriorEntanglementContext,
    physicalAMPSLateEarlyEntanglementContext,
    physicalBipartiteEntanglementContext,
    BipartiteEntanglementModel.SelectedBipartiteSetupAt,
    BipartiteEntanglementModel.PureJointStateAt,
    selectedModel, modelAt]
  all_goals simp

theorem amps_positive_late_mode_entropy_and_ssa_are_independent_inputs :
    0 < physicalAMPSOldHoleReadout.outgoingLateModeEntropyValue ∧
      physicalAMPSOldHoleReadout.strongSubadditivityApplicable = true ∧
        physicalAMPSLateThermalEntropyErasedControl.outgoingLateModeEntropyValue =
            0 ∧
          physicalAMPSSSAApplicabilityErasedControl.strongSubadditivityApplicable =
            false := by
  norm_num [physicalAMPSLateThermalEntropyErasedControl,
    physicalAMPSSSAApplicabilityErasedControl, physicalAMPSOldHoleReadout,
    physicalCKWBellPairReadout]

theorem amps_possible_early_measurement_does_not_require_its_performance :
    physicalAMPSOldHoleReadout.actualEarlyRadiationMeasurementPerformed =
        false ∧
      physicalAMPSOldHoleReadout.possibleEarlyRadiationMeasurementSuffices =
          true ∧
        physicalAMPSActualMeasurementRequiredControl.actualEarlyRadiationMeasurementPerformed =
            true ∧
          physicalAMPSActualMeasurementRequiredControl.possibleEarlyRadiationMeasurementSuffices =
              false := by
  norm_num [physicalAMPSActualMeasurementRequiredControl,
    physicalAMPSOldHoleReadout, physicalCKWBellPairReadout]

theorem amps_high_partial_wave_extension_requires_mining_record_in_late_radiation :
    physicalAMPSQualifiedMiningReadout.highAngularMomentumMiningAssumed =
        true ∧
      physicalAMPSQualifiedMiningReadout.miningRecordIncludedInLateRadiation =
          true ∧
        physicalAMPSMiningRecordErasedControl.highAngularMomentumMiningAssumed =
            true ∧
          physicalAMPSMiningRecordErasedControl.miningRecordIncludedInLateRadiation =
              false := by
  norm_num [physicalAMPSQualifiedMiningReadout,
    physicalAMPSMiningRecordErasedControl,
    physicalAMPSOldHoleReadout, physicalCKWBellPairReadout]

theorem amps_firewall_and_exterior_dynamics_are_open_distinct_alternatives :
    physicalFirewallAlternativeSelection.OpenAlternativePairAt
        .infallingFirewall .macroscopicExteriorDynamics
          .almheiriMarolfPolchinskiSully2012 ∧
      physicalEntanglementPossibility.TentativeAt
          physicalEntanglementEstablishment
          .firewallResolution .almheiriMarolfPolchinskiSully2012 ∧
        physicalEntanglementPossibility.TentativeAt
            physicalEntanglementEstablishment
            .novelExteriorDynamicsResolution
              .almheiriMarolfPolchinskiSully2012 := by
  simp [AlternativeSelectionStatusContext.OpenAlternativePairAt,
    PossibilityStatusContext.TentativeAt,
    physicalFirewallAlternativeSelection,
    physicalEntanglementPossibility, physicalEntanglementEstablishment]

theorem entanglement_source_overclaims_remain_epistemically_unestablished :
    ¬physicalEntanglementEstablishment.establishedAt
        .entanglementFormationAdditiveMonogamy
          .coffmanKunduWootters2000 ∧
      ¬physicalEntanglementEstablishment.establishedAt
          .mixedStateUsesUnmodifiedPureParentTangle
            .coffmanKunduWootters2000 ∧
        ¬physicalEntanglementEstablishment.establishedAt
            .universalFirewallEstablished
              .almheiriMarolfPolchinskiSully2012 ∧
          ¬physicalEntanglementEstablishment.establishedAt
              .uniquelySelectedPostulateFailure
                .almheiriMarolfPolchinskiSully2012 ∧
            ¬physicalEntanglementEstablishment.establishedAt
                .youngHolePagePurification
                  .almheiriMarolfPolchinskiSully2012 ∧
              ¬physicalEntanglementEstablishment.establishedAt
                  .rindlerHorizonOldHoleArgument
                    .almheiriMarolfPolchinskiSully2012 ∧
                ¬physicalEntanglementEstablishment.establishedAt
                    .exteriorObserverNecessarilySeesFirewall
                      .almheiriMarolfPolchinskiSully2012 := by
  simp [physicalEntanglementEstablishment]

theorem
    entanglement_distinguishes_three_qubit_tangles_old_hole_purification_vacuum_and_conditional_firewalls :
    PhysicalCKWPureThreeQubitTangleAt
        physicalCKWSingleExcitationReadout ∧
      PhysicalCKWPureThreeQubitTangleAt physicalCKWGHZReadout ∧
        PhysicalCKWMixedConvexRoofTangleAt
            physicalCKWMixedConvexRoofReadout ∧
          physicalCKWGHZReadout.firstPairModel.SeparableAt ∧
            physicalCKWSingleExcitationReadout.residualThreeTangleValue = 0 ∧
              physicalCKWGHZReadout.residualThreeTangleValue = 1 ∧
                PhysicalAMPSOldHolePagePurificationAt
                    physicalAMPSOldHoleReadout ∧
                  PhysicalAMPSSmoothHorizonVacuumAt
                      physicalAMPSOldHoleReadout ∧
                    ¬PhysicalAMPSStrongSubadditivityAt
                        physicalAMPSOldHoleReadout ∧
                      PhysicalAMPSStrongSubadditivityAt
                          physicalAMPSNoDramaAbandonedReadout ∧
                        PhysicalAMPSStrongSubadditivityAt
                            physicalAMPSUnitarityAbandonedReadout ∧
                          physicalFirewallAlternativeSelection.OpenAlternativePairAt
                                .infallingFirewall
                                .macroscopicExteriorDynamics
                                .almheiriMarolfPolchinskiSully2012 ∧
                            physicalEntanglementPossibility.TentativeAt
                                physicalEntanglementEstablishment
                                .arbitraryQubitMonogamy
                                  .coffmanKunduWootters2000 := by
  refine ⟨physical_ckw_single_excitation_saturation_is_nonvacuous.1,
    physical_ckw_ghz_collective_tangle_is_nonvacuous.1,
    physical_ckw_mixed_convex_roof_is_nonvacuous.1,
    ckw_ghz_pairs_are_classical_separable_not_pairwise_entangled.2.2.1,
    physical_ckw_single_excitation_saturation_is_nonvacuous.2.2.2.2,
    physical_ckw_ghz_collective_tangle_is_nonvacuous.2.2.2,
    physical_amps_old_hole_page_purification_is_nonvacuous.1,
    physical_amps_smooth_horizon_vacuum_is_nonvacuous.1,
    amps_old_hole_vacuum_and_purification_violate_strong_subadditivity.2.2.2,
    physical_amps_abandoning_no_drama_preserves_unitary_purification.2.1,
    physical_amps_abandoning_unitarity_preserves_smooth_horizon.2.1,
    amps_firewall_and_exterior_dynamics_are_open_distinct_alternatives.1,
    ckw_arbitrary_qubit_conjecture_and_higher_dimensions_stay_open.1⟩

end

end Countermodels

end BipartiteEntanglementContext

/-! ## Finite Density Operators and Product-Mixture Separability -/

namespace FiniteQuantumState

open Matrix
open scoped BigOperators ComplexOrder Kronecker

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe uA uB uC

abbrev Operator (Basis : Type uA) := Matrix Basis Basis Complex

/-- A finite quantum state is positive semidefinite and has unit trace. -/
def IsDensity {Basis : Type uA} [Fintype Basis]
    (rho : Operator Basis) : Prop :=
  rho.PosSemidef /\ Matrix.trace rho = 1

/-- For a normalized positive operator, idempotence expresses rank-one purity. -/
def IsPure {Basis : Type uA} [Fintype Basis]
    (rho : Operator Basis) : Prop :=
  IsDensity rho /\ rho * rho = rho

def outer {Basis : Type uA} (ket : Basis -> Complex) : Operator Basis :=
  Matrix.vecMulVec ket (star ket)

def tensorKet {A : Type uA} {B : Type uB}
    (left : A -> Complex) (right : B -> Complex) : A × B -> Complex :=
  fun index => left index.1 * right index.2

def partialTraceRight {A : Type uA} {B : Type uB} [Fintype B]
    (rho : Operator (A × B)) : Operator A :=
  fun i j => ∑ b, rho (i, b) (j, b)

def partialTraceLeft {A : Type uA} {B : Type uB} [Fintype A]
    (rho : Operator (A × B)) : Operator B :=
  fun i j => ∑ a, rho (a, i) (a, j)

/-- Transpose only the second factor in the specified product basis. -/
def partialTransposeRight {A : Type uA} {B : Type uB}
    (rho : Operator (A × B)) : Operator (A × B) :=
  fun i j => rho (i.1, j.2) (j.1, i.2)

/-- Proof-free data for a finite convex decomposition into product states. -/
structure ProductMixture (A : Type uA) (B : Type uB) (count : Nat) where
  weight : Fin count -> Real
  leftState : Fin count -> Operator A
  rightState : Fin count -> Operator B

namespace ProductMixture

variable {A : Type uA} {B : Type uB} {count : Nat}

def matrix (mixture : ProductMixture A B count) : Operator (A × B) :=
  ∑ i, mixture.weight i •
    (mixture.leftState i ⊗ₖ mixture.rightState i)

def Admissible [Fintype A] [Fintype B]
    (mixture : ProductMixture A B count) : Prop :=
  (∀ i, 0 <= mixture.weight i) /\
    (∑ i, mixture.weight i) = 1 /\
      ∀ i, IsDensity (mixture.leftState i) /\
        IsDensity (mixture.rightState i)

end ProductMixture

/-- Separability is an actual finite convex product decomposition. -/
def Separable {A : Type uA} {B : Type uB} [Fintype A] [Fintype B]
    (rho : Operator (A × B)) : Prop :=
  ∃ count, ∃ mixture : ProductMixture A B count,
    mixture.Admissible /\ rho = mixture.matrix

theorem outer_posSemidef {A : Type uA} [Fintype A]
    (ket : A -> Complex) : (outer ket).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star ket

theorem trace_outer {A : Type uA} [Fintype A]
    (ket : A -> Complex) :
    Matrix.trace (outer ket) = ((∑ i, Complex.normSq (ket i) : Real) : Complex) := by
  simp [outer, Matrix.trace_vecMulVec, dotProduct, Complex.mul_conj]

theorem scaled_outer_isDensity {A : Type uA} [Fintype A]
    (ket : A -> Complex) (weight : Real) (nonnegative : 0 <= weight)
    (normalized : weight * (∑ i, Complex.normSq (ket i)) = 1) :
    IsDensity (weight • outer ket) := by
  refine ⟨(outer_posSemidef ket).smul nonnegative, ?_⟩
  rw [Matrix.trace_smul, trace_outer, Complex.real_smul, ← Complex.ofReal_mul,
    normalized, Complex.ofReal_one]

theorem product_isDensity {A : Type uA} {B : Type uB}
    [Fintype A] [Fintype B] {left : Operator A} {right : Operator B}
    (leftDensity : IsDensity left) (rightDensity : IsDensity right) :
    IsDensity (left ⊗ₖ right) := by
  exact ⟨leftDensity.1.kronecker rightDensity.1,
    by simp [Matrix.trace_kronecker, leftDensity.2, rightDensity.2]⟩

theorem product_isPure {A : Type uA} {B : Type uB}
    [Fintype A] [Fintype B] {left : Operator A} {right : Operator B}
    (leftPure : IsPure left) (rightPure : IsPure right) :
    IsPure (left ⊗ₖ right) := by
  refine ⟨product_isDensity leftPure.1 rightPure.1, ?_⟩
  rw [← Matrix.mul_kronecker_mul, leftPure.2, rightPure.2]

theorem reindex_preserves_density {A : Type uA} {B : Type uB}
    [Fintype A] [Fintype B] (equivalence : A ≃ B)
    {rho : Operator A} (density : IsDensity rho) :
    IsDensity (Matrix.reindex equivalence equivalence rho) := by
  refine ⟨density.1.submatrix equivalence.symm, ?_⟩
  change (∑ i, rho (equivalence.symm i) (equivalence.symm i)) = 1
  exact (equivalence.symm.sum_comp (fun i => rho i i)).trans density.2

theorem reindex_preserves_purity {A : Type uA} {B : Type uB}
    [Fintype A] [Fintype B] (equivalence : A ≃ B)
    {rho : Operator A} (pure : IsPure rho) :
    IsPure (Matrix.reindex equivalence equivalence rho) := by
  refine ⟨reindex_preserves_density equivalence pure.1, ?_⟩
  change rho.submatrix equivalence.symm equivalence.symm *
      rho.submatrix equivalence.symm equivalence.symm =
    rho.submatrix equivalence.symm equivalence.symm
  rw [Matrix.submatrix_mul_equiv, pure.2]

theorem reindex_density_iff {A : Type uA} {B : Type uB}
    [Fintype A] [Fintype B] (equivalence : A ≃ B) (rho : Operator A) :
    IsDensity (Matrix.reindex equivalence equivalence rho) ↔ IsDensity rho := by
  constructor
  · intro density
    have back := reindex_preserves_density equivalence.symm density
    have cancellation : Matrix.reindex equivalence.symm equivalence.symm
        (Matrix.reindex equivalence equivalence rho) = rho := by
      ext i j
      simp [Matrix.reindex_apply]
    rwa [cancellation] at back
  · exact reindex_preserves_density equivalence

theorem partialTraceRight_preserves_density
    {A : Type uA} {B : Type uB} [Fintype A] [Fintype B]
    {rho : Operator (A × B)} (density : IsDensity rho) :
    IsDensity (partialTraceRight rho) := by
  have expansion : partialTraceRight rho =
      ∑ b : B, rho.submatrix (fun a => (a, b)) (fun a => (a, b)) := by
    ext i j
    simp [partialTraceRight, Matrix.sum_apply]
  constructor
  · rw [expansion]
    exact Matrix.posSemidef_sum _ fun b _ => density.1.submatrix (fun a => (a, b))
  · simpa [partialTraceRight, Matrix.trace, Fintype.sum_prod_type] using density.2

/-!
## Recorded Two-Branch Reduction

Zeh 1970, p. 73 equation (9), and Wootters-Zurek 1982, p. 802 equation
(4), independently require this subsystem reduction. The finite record
basis is arbitrary. Photon-pair embeddings, Hamiltonian decoupling,
cloning comparisons, and outcome interpretation remain paper-local.
-/

theorem normalized_outer_isPure {Basis : Type uA} [Fintype Basis]
    (ket : Basis -> Complex) (normalized : (∑ i, Complex.normSq (ket i)) = 1) :
    IsPure (outer ket) := by
  have density : IsDensity (outer ket) := by
    refine ⟨outer_posSemidef _, ?_⟩
    rw [trace_outer, normalized, Complex.ofReal_one]
  refine ⟨density, ?_⟩
  have inner : star ket ⬝ᵥ ket = (1 : Complex) := by
    change (∑ i, (starRingEnd Complex) (ket i) * ket i) = 1
    simp only [← Complex.normSq_eq_conj_mul_self,
      ← Complex.ofReal_sum, normalized, Complex.ofReal_one]
  change Matrix.vecMulVec _ _ * Matrix.vecMulVec _ _ = _
  rw [Matrix.vecMulVec_mul_vecMulVec, inner, one_smul]
  rfl

structure TwoBranchRecordState (RecordBasis : Type uC) where
  amplitude : Fin 2 -> Complex
  environmentRecord : Fin 2 -> RecordBasis -> Complex

namespace TwoBranchRecordState

variable {RecordBasis : Type uC} [Fintype RecordBasis]

def ket (state : TwoBranchRecordState RecordBasis) : Fin 2 × RecordBasis -> Complex :=
  fun index => state.amplitude index.1 * state.environmentRecord index.1 index.2

def globalDensity (state : TwoBranchRecordState RecordBasis) : Operator (Fin 2 × RecordBasis) :=
  outer state.ket

def reducedDensity (state : TwoBranchRecordState RecordBasis) : Operator (Fin 2) :=
  partialTraceRight state.globalDensity

def weight (state : TwoBranchRecordState RecordBasis) (branch : Fin 2) : Real :=
  Complex.normSq (state.amplitude branch)

def recordOverlap (state : TwoBranchRecordState RecordBasis) : Complex :=
  ∑ e, state.environmentRecord 0 e * star (state.environmentRecord 1 e)

def purity {Basis : Type uA} [Fintype Basis] (density : Operator Basis) : Real :=
  (Matrix.trace (density * density)).re

def Normalized (state : TwoBranchRecordState RecordBasis) : Prop :=
  (∑ i, state.weight i) = 1 ∧
    ∀ i, (∑ e, Complex.normSq (state.environmentRecord i e)) = 1

theorem ket_is_normalized (state : TwoBranchRecordState RecordBasis)
    (normalized : state.Normalized) :
    (∑ i, Complex.normSq (state.ket i)) = 1 := by
  simp only [ket, Fintype.sum_prod_type, Complex.normSq_mul,
    ← Finset.mul_sum, normalized.2, mul_one]
  exact normalized.1

theorem actual_global_state_is_pure (state : TwoBranchRecordState RecordBasis)
    (normalized : state.Normalized) : IsPure state.globalDensity :=
  normalized_outer_isPure state.ket (state.ket_is_normalized normalized)

theorem actual_reduced_state_is_density (state : TwoBranchRecordState RecordBasis)
    (normalized : state.Normalized) : IsDensity state.reducedDensity :=
  partialTraceRight_preserves_density (state.actual_global_state_is_pure normalized).1

theorem global_purity_is_one (state : TwoBranchRecordState RecordBasis)
    (normalized : state.Normalized) : purity state.globalDensity = 1 := by
  have pure := state.actual_global_state_is_pure normalized
  simp [purity, pure.2, pure.1.2]

theorem reduced_entry (state : TwoBranchRecordState RecordBasis) (i j : Fin 2) :
    state.reducedDensity i j = state.amplitude i * star (state.amplitude j) *
      ∑ e, state.environmentRecord i e * star (state.environmentRecord j e) := by
  simp only [reducedDensity, partialTraceRight, globalDensity, outer,
    Matrix.vecMulVec_apply, Pi.star_apply, ket, StarMul.star_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  ring

theorem reduced_diagonal (state : TwoBranchRecordState RecordBasis)
    (normalized : state.Normalized) (i : Fin 2) :
    state.reducedDensity i i = (state.weight i : Complex) := by
  rw [reduced_entry]
  have norm : (∑ e, state.environmentRecord i e * star (state.environmentRecord i e)) =
      (1 : Complex) := by
    simpa [Complex.mul_conj, ← Complex.ofReal_sum] using
      congrArg Complex.ofReal (normalized.2 i)
  rw [norm, mul_one]
  simp [weight, Complex.mul_conj]

theorem reduced_off_diagonal (state : TwoBranchRecordState RecordBasis) :
    state.reducedDensity 0 1 =
      state.amplitude 0 * star (state.amplitude 1) * state.recordOverlap :=
  state.reduced_entry 0 1

theorem reduced_conjugate_entry (state : TwoBranchRecordState RecordBasis) (i j : Fin 2) :
    state.reducedDensity j i = star (state.reducedDensity i j) := by
  simp only [reducedDensity, partialTraceRight, globalDensity, outer,
    Matrix.vecMulVec_apply, Pi.star_apply, star_sum, StarMul.star_mul, star_star]

theorem actual_reduced_purity (state : TwoBranchRecordState RecordBasis)
    (normalized : state.Normalized) :
    purity state.reducedDensity = state.weight 0 ^ 2 + state.weight 1 ^ 2 +
      2 * state.weight 0 * state.weight 1 * Complex.normSq state.recordOverlap := by
  simp only [purity, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two]
  rw [state.reduced_conjugate_entry 0 1, state.reduced_diagonal normalized 0,
    state.reduced_diagonal normalized 1]
  have right (z : Complex) : z * star z = (Complex.normSq z : Complex) :=
    Complex.mul_conj z
  have left (z : Complex) : star z * z = (Complex.normSq z : Complex) :=
    Complex.normSq_eq_conj_mul_self.symm
  rw [right, left, state.reduced_off_diagonal]
  simp only [Complex.normSq_mul, Complex.add_re,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  change _ = Complex.normSq (state.amplitude 0) ^ 2 +
    Complex.normSq (state.amplitude 1) ^ 2 +
      2 * Complex.normSq (state.amplitude 0) * Complex.normSq (state.amplitude 1) * _
  simp only [show ∀ z : Complex, Complex.normSq (star z) = Complex.normSq z
    from Complex.normSq_conj]
  dsimp [weight]
  ring

theorem reduced_purity_loss (state : TwoBranchRecordState RecordBasis)
    (normalized : state.Normalized) :
    1 - purity state.reducedDensity =
      2 * state.weight 0 * state.weight 1 * (1 - Complex.normSq state.recordOverlap) := by
  rw [state.actual_reduced_purity normalized]
  have total : state.weight 0 + state.weight 1 = 1 := by
    simpa [Fin.sum_univ_two] using normalized.1
  nlinarith [sq_nonneg (state.weight 0 + state.weight 1)]

theorem distinguished_records_give_actual_mixedness (state : TwoBranchRecordState RecordBasis)
    (normalized : state.Normalized)
    (populated : 0 < state.weight 0 ∧ 0 < state.weight 1)
    (distinguished : Complex.normSq state.recordOverlap < 1) :
    IsDensity state.reducedDensity ∧ purity state.reducedDensity < 1 ∧
      ¬IsPure state.reducedDensity := by
  have loss := state.reduced_purity_loss normalized
  have positive : 0 < 2 * state.weight 0 * state.weight 1 *
      (1 - Complex.normSq state.recordOverlap) :=
    mul_pos (mul_pos (mul_pos (by norm_num) populated.1) populated.2)
      (sub_pos.mpr distinguished)
  have bound : purity state.reducedDensity < 1 := by linarith
  refine ⟨state.actual_reduced_state_is_density normalized, bound, ?_⟩
  intro pure
  have value : purity state.reducedDensity = 1 := by
    simp [purity, pure.2, pure.1.2]
  linarith

/-- An actual populated composite state and its reduced density, without
assuming diagonalization, collapse, or a selected outcome. The explicit
coefficient cast avoids reusing a diagnostic's cached numeral proof. -/
def NonvacuousRecordedBranchReductionAt (state : TwoBranchRecordState RecordBasis) : Prop :=
  state.Normalized ∧ 0 < state.weight 0 ∧ 0 < state.weight 1 ∧
    IsPure state.globalDensity ∧ IsDensity state.reducedDensity ∧
      (∀ i, state.reducedDensity i i = (state.weight i : Complex)) ∧
      state.reducedDensity 0 1 =
        state.amplitude 0 * star (state.amplitude 1) * state.recordOverlap ∧
      purity state.reducedDensity = state.weight 0 ^ 2 + state.weight 1 ^ 2 +
        ((2 : Nat) : Real) * state.weight 0 * state.weight 1 * Complex.normSq state.recordOverlap

theorem normalized_populated_records_realize_reduction
    (state : TwoBranchRecordState RecordBasis)
    (normalized : state.Normalized)
    (populated : 0 < state.weight 0 ∧ 0 < state.weight 1) :
    state.NonvacuousRecordedBranchReductionAt :=
  ⟨normalized, populated.1, populated.2, state.actual_global_state_is_pure normalized,
    state.actual_reduced_state_is_density normalized, state.reduced_diagonal normalized,
    state.reduced_off_diagonal, state.actual_reduced_purity normalized⟩

theorem equal_records_reduce_to_amplitude_density
    (state : TwoBranchRecordState RecordBasis) (normalized : state.Normalized)
    (equal : state.environmentRecord 0 = state.environmentRecord 1) :
    state.reducedDensity = outer state.amplitude := by
  have common (i : Fin 2) : state.environmentRecord i = state.environmentRecord 0 := by
    fin_cases i
    · rfl
    · exact equal.symm
  have recordNorm : (∑ e, state.environmentRecord 0 e * star (state.environmentRecord 0 e)) =
      (1 : Complex) := by
    simpa [Complex.mul_conj, ← Complex.ofReal_sum] using
      congrArg Complex.ofReal (normalized.2 0)
  ext i j
  rw [state.reduced_entry, common i, common j, recordNorm, mul_one]
  rfl

theorem equal_records_leave_the_reduced_state_pure
    (state : TwoBranchRecordState RecordBasis) (normalized : state.Normalized)
    (equal : state.environmentRecord 0 = state.environmentRecord 1) :
    IsPure state.reducedDensity := by
  rw [state.equal_records_reduce_to_amplitude_density normalized equal]
  exact normalized_outer_isPure state.amplitude normalized.1

end TwoBranchRecordState

theorem partialTraceLeft_preserves_density
    {A : Type uA} {B : Type uB} [Fintype A] [Fintype B]
    {rho : Operator (A × B)} (density : IsDensity rho) :
    IsDensity (partialTraceLeft rho) := by
  have expansion : partialTraceLeft rho =
      ∑ a : A, rho.submatrix (fun b => (a, b)) (fun b => (a, b)) := by
    ext i j
    simp [partialTraceLeft, Matrix.sum_apply]
  constructor
  · rw [expansion]
    exact Matrix.posSemidef_sum _ fun a _ => density.1.submatrix (fun b => (a, b))
  · change (∑ b, ∑ a, rho (a, b) (a, b)) = 1
    rw [Finset.sum_comm]
    simpa only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type] using density.2

theorem partialTraceRight_product
    {A : Type uA} {B : Type uB} [Fintype B]
    (left : Operator A) (right : Operator B) :
    partialTraceRight (left ⊗ₖ right) = Matrix.trace right • left := by
  ext i j
  simp [partialTraceRight, Matrix.trace, ← Finset.mul_sum, mul_comm]

theorem partialTraceLeft_product
    {A : Type uA} {B : Type uB} [Fintype A]
    (left : Operator A) (right : Operator B) :
    partialTraceLeft (left ⊗ₖ right) = Matrix.trace left • right := by
  ext i j
  simp [partialTraceLeft, Matrix.trace, ← Finset.sum_mul]

theorem partialTransposeRight_product
    {A : Type uA} {B : Type uB}
    (left : Operator A) (right : Operator B) :
    partialTransposeRight (left ⊗ₖ right) = left ⊗ₖ right.transpose := rfl

theorem partialTransposeRight_real_smul
    {A : Type uA} {B : Type uB} (weight : Real)
    (rho : Operator (A × B)) :
    partialTransposeRight (weight • rho) = weight • partialTransposeRight rho := rfl

theorem partialTransposeRight_sum
    {A : Type uA} {B : Type uB} {I : Type uC} [Fintype I]
    (states : I -> Operator (A × B)) :
    partialTransposeRight (∑ i, states i) =
      ∑ i, partialTransposeRight (states i) := by
  ext i j
  simp [partialTransposeRight, Matrix.sum_apply]

theorem ProductMixture.isDensity
    {A : Type uA} {B : Type uB} [Fintype A] [Fintype B] {count : Nat}
    (mixture : ProductMixture A B count) (admissible : mixture.Admissible) :
    IsDensity mixture.matrix := by
  constructor
  · exact Matrix.posSemidef_sum _ fun i _ =>
      ((admissible.2.2 i).1.1.kronecker (admissible.2.2 i).2.1).smul
        (admissible.1 i)
  · have normalized (i : Fin count) :
        Matrix.trace (mixture.leftState i ⊗ₖ mixture.rightState i) = 1 :=
      (product_isDensity (admissible.2.2 i).1 (admissible.2.2 i).2).2
    change Matrix.trace (∑ i, mixture.weight i •
      (mixture.leftState i ⊗ₖ mixture.rightState i)) = 1
    simp only [Matrix.trace_sum, Matrix.trace_smul, normalized, Complex.real_smul,
      mul_one]
    simpa using congrArg (fun value : Real => (value : Complex)) admissible.2.1

theorem ProductMixture.positive_partial_transpose
    {A : Type uA} {B : Type uB} [Fintype A] [Fintype B] {count : Nat}
    (mixture : ProductMixture A B count) (admissible : mixture.Admissible) :
    (partialTransposeRight mixture.matrix).PosSemidef := by
  rw [ProductMixture.matrix, partialTransposeRight_sum]
  apply Matrix.posSemidef_sum
  intro i _
  rw [partialTransposeRight_real_smul, partialTransposeRight_product]
  exact ((admissible.2.2 i).1.1.kronecker
    (admissible.2.2 i).2.1.transpose).smul (admissible.1 i)

theorem separable_isDensity
    {A : Type uA} {B : Type uB} [Fintype A] [Fintype B]
    {rho : Operator (A × B)} (separable : Separable rho) : IsDensity rho := by
  rcases separable with ⟨_, mixture, admissible, rfl⟩
  exact mixture.isDensity admissible

theorem separable_positive_partial_transpose
    {A : Type uA} {B : Type uB} [Fintype A] [Fintype B]
    {rho : Operator (A × B)} (separable : Separable rho) :
    (partialTransposeRight rho).PosSemidef := by
  rcases separable with ⟨_, mixture, admissible, rfl⟩
  exact mixture.positive_partial_transpose admissible

theorem product_separable
    {A : Type uA} {B : Type uB} [Fintype A] [Fintype B]
    {left : Operator A} {right : Operator B}
    (leftDensity : IsDensity left) (rightDensity : IsDensity right) :
    Separable (left ⊗ₖ right) := by
  refine ⟨1, ⟨fun _ => 1, fun _ => left, fun _ => right⟩, ?_, ?_⟩
  · exact ⟨by simp, by simp, fun _ => ⟨leftDensity, rightDensity⟩⟩
  · simp [ProductMixture.matrix]

/-- A negative partial-transpose quadratic form is a calibrated witness. -/
def pptWitness {A : Type uA} {B : Type uB} [Fintype A] [Fintype B]
    (testVector : A × B -> Complex) (rho : Operator (A × B)) : Real :=
  -(star testVector ⬝ᵥ (partialTransposeRight rho *ᵥ testVector)).re

theorem separable_pptWitness_nonpositive
    {A : Type uA} {B : Type uB} [Fintype A] [Fintype B]
    (testVector : A × B -> Complex) {rho : Operator (A × B)}
    (separable : Separable rho) : pptWitness testVector rho <= 0 := by
  exact neg_nonpos.mpr
    ((separable_positive_partial_transpose separable).re_dotProduct_nonneg testVector)

theorem positive_pptWitness_not_separable
    {A : Type uA} {B : Type uB} [Fintype A] [Fintype B]
    (testVector : A × B -> Complex) {rho : Operator (A × B)}
    (positive : 0 < pptWitness testVector rho) : ¬Separable rho := by
  intro separable
  exact (not_lt_of_ge (separable_pptWitness_nonpositive testVector separable)) positive

abbrev QubitBasis := Fin 2
abbrev PairBasis := QubitBasis × QubitBasis

def ketZero : QubitBasis -> Complex := ![1, 0]
def ketOne : QubitBasis -> Complex := ![0, 1]
def zeroState : Operator QubitBasis := outer ketZero
def oneState : Operator QubitBasis := outer ketOne
def maximallyMixedQubit : Operator QubitBasis := (1 / 2 : Real) • 1

def singletVector : PairBasis -> Complex :=
  tensorKet ketZero ketOne - tensorKet ketOne ketZero

def bellPairVector : PairBasis -> Complex :=
  tensorKet ketZero ketZero + tensorKet ketOne ketOne

def singlet : Operator PairBasis := (1 / 2 : Real) • outer singletVector
def bellPair : Operator PairBasis := (1 / 2 : Real) • outer bellPairVector

def classicalPairMixture : ProductMixture QubitBasis QubitBasis 2 where
  weight := fun _ => 1 / 2
  leftState := ![zeroState, oneState]
  rightState := ![zeroState, oneState]

def classicalPair : Operator PairBasis := classicalPairMixture.matrix

def pauliX : Operator QubitBasis := !![0, 1; 1, 0]
def pauliY : Operator QubitBasis := !![0, -Complex.I; Complex.I, 0]
def pauliZ : Operator QubitBasis := !![1, 0; 0, -1]

def spinObservable (x y z : Real) : Operator QubitBasis :=
  x • pauliX + y • pauliY + z • pauliZ

def expectation {A : Type uA} [Fintype A]
    (rho observable : Operator A) : Real :=
  (Matrix.trace (rho * observable)).re

theorem expectation_add {A : Type uA} [Fintype A]
    (left right observable : Operator A) :
    expectation (left + right) observable =
      expectation left observable + expectation right observable := by
  simp [expectation, Matrix.add_mul]

theorem expectation_real_smul {A : Type uA} [Fintype A]
    (weight : Real) (rho observable : Operator A) :
    expectation (weight • rho) observable = weight * expectation rho observable := by
  simp [expectation, Matrix.smul_mul, Complex.real_smul]

/-- Dimensionless von Neumann entropy, with spectral multiplicities retained. -/
def vonNeumannEntropy {A : Type uA} [Fintype A] [DecidableEq A]
    (rho : Operator A) : Real :=
  (rho.charpoly.roots.map (fun value => Real.negMulLog value.re)).sum

theorem vonNeumannEntropy_reindex {A : Type uA} {B : Type uB}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (equivalence : A ≃ B) (rho : Operator A) :
    vonNeumannEntropy (Matrix.reindex equivalence equivalence rho) =
      vonNeumannEntropy rho := by
  simp only [vonNeumannEntropy, Matrix.charpoly_reindex]

theorem vonNeumannEntropy_eq_eigenvalue_sum
    {A : Type uA} [Fintype A] [DecidableEq A]
    (rho : Operator A) (hermitian : rho.IsHermitian) :
    vonNeumannEntropy rho = ∑ i, Real.negMulLog (hermitian.eigenvalues i) := by
  simp [vonNeumannEntropy, hermitian.roots_charpoly_eq_eigenvalues,
    Multiset.map_map]

theorem vonNeumannEntropy_diagonal
    {A : Type uA} [Fintype A] [DecidableEq A] (p : A -> Real) :
    vonNeumannEntropy (Matrix.diagonal (fun i => (p i : Complex))) =
      ∑ i, Real.negMulLog (p i) := by
  rw [vonNeumannEntropy, Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp [Multiset.map_map]
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

theorem vonNeumannEntropy_nonnegative
    {A : Type uA} [Fintype A] [DecidableEq A]
    (rho : Operator A) (density : IsDensity rho) : 0 <= vonNeumannEntropy rho := by
  let hermitian := density.1.isHermitian
  have normalized : (∑ i, hermitian.eigenvalues i) = 1 := by
    have trace := density.2
    rw [hermitian.trace_eq_sum_eigenvalues] at trace
    simpa using congrArg Complex.re trace
  have nonnegative (i : A) : 0 <= hermitian.eigenvalues i :=
    density.1.eigenvalues_nonneg i
  rw [vonNeumannEntropy_eq_eigenvalue_sum rho hermitian]
  apply Finset.sum_nonneg
  intro i _
  apply Real.negMulLog_nonneg (nonnegative i)
  calc
    hermitian.eigenvalues i <= ∑ j, hermitian.eigenvalues j :=
      Finset.single_le_sum (fun j _ => nonnegative j) (Finset.mem_univ i)
    _ = 1 := normalized

theorem pure_vonNeumannEntropy_zero
    {A : Type uA} [Fintype A] [DecidableEq A]
    (rho : Operator A) (pure : IsPure rho) : vonNeumannEntropy rho = 0 := by
  let hermitian := pure.1.1.isHermitian
  have diagonalIdempotent := congrArg
    (Unitary.conjStarAlgAut Complex _ (star hermitian.eigenvectorUnitary)) pure.2
  rw [map_mul, hermitian.conjStarAlgAut_star_eigenvectorUnitary] at diagonalIdempotent
  have values (i : A) :
      hermitian.eigenvalues i = 0 ∨ hermitian.eigenvalues i = 1 := by
    have entry := congrArg (fun matrix : Operator A => matrix i i) diagonalIdempotent
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
      Function.comp_apply] at entry
    have realEntry : hermitian.eigenvalues i * hermitian.eigenvalues i =
        hermitian.eigenvalues i := by exact_mod_cast entry
    have factored : hermitian.eigenvalues i * (hermitian.eigenvalues i - 1) = 0 := by
      nlinarith only [realEntry]
    rcases mul_eq_zero.mp factored with zero | one
    · exact Or.inl zero
    · exact Or.inr (sub_eq_zero.mp one)
  rw [vonNeumannEntropy_eq_eigenvalue_sum rho hermitian]
  apply Finset.sum_eq_zero
  intro i _
  rcases values i with zero | one
  · simp [zero]
  · simp [one]

theorem zeroState_isDensity : IsDensity zeroState := by
  simpa [zeroState] using
    scaled_outer_isDensity ketZero 1 (by norm_num)
      (by norm_num [ketZero, Fin.sum_univ_two])

theorem oneState_isDensity : IsDensity oneState := by
  simpa [oneState] using
    scaled_outer_isDensity ketOne 1 (by norm_num)
      (by norm_num [ketOne, Fin.sum_univ_two])

theorem zeroState_isPure : IsPure zeroState := by
  refine ⟨zeroState_isDensity, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [zeroState, outer, ketZero, Matrix.mul_apply,
      Matrix.vecMulVec_apply, Fin.sum_univ_two]

theorem oneState_isPure : IsPure oneState := by
  refine ⟨oneState_isDensity, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [oneState, outer, ketOne, Matrix.mul_apply,
      Matrix.vecMulVec_apply, Fin.sum_univ_two]

theorem classicalPairMixture_admissible : classicalPairMixture.Admissible := by
  refine ⟨by intro i; norm_num [classicalPairMixture],
    by norm_num [classicalPairMixture, Fin.sum_univ_two], ?_⟩
  intro i
  fin_cases i
  · exact ⟨zeroState_isDensity, zeroState_isDensity⟩
  · exact ⟨oneState_isDensity, oneState_isDensity⟩

theorem classicalPair_separable : Separable classicalPair :=
  ⟨2, classicalPairMixture, classicalPairMixture_admissible, rfl⟩

theorem classicalPair_isDensity : IsDensity classicalPair :=
  separable_isDensity classicalPair_separable

theorem singlet_isDensity : IsDensity singlet := by
  apply scaled_outer_isDensity
  · norm_num
  · norm_num [singletVector, tensorKet, ketZero, ketOne,
      Fintype.sum_prod_type, Fin.sum_univ_two]

theorem bellPair_isDensity : IsDensity bellPair := by
  apply scaled_outer_isDensity
  · norm_num
  · norm_num [bellPairVector, tensorKet, ketZero, ketOne,
      Fintype.sum_prod_type, Fin.sum_univ_two]

theorem singlet_isPure : IsPure singlet := by
  refine ⟨singlet_isDensity, ?_⟩
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [singlet, outer, singletVector, tensorKet, ketZero, ketOne,
      Matrix.mul_apply, Matrix.vecMulVec_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Complex.real_smul]

theorem bellPair_isPure : IsPure bellPair := by
  refine ⟨bellPair_isDensity, ?_⟩
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [bellPair, outer, bellPairVector, tensorKet, ketZero, ketOne,
      Matrix.mul_apply, Matrix.vecMulVec_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Complex.real_smul]

theorem singlet_has_positive_pptWitness : pptWitness bellPairVector singlet = 1 := by
  norm_num [pptWitness, partialTransposeRight, singlet, outer,
    bellPairVector, singletVector, tensorKet, ketZero, ketOne,
    Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Complex.real_smul]

theorem bellPair_has_positive_pptWitness : pptWitness singletVector bellPair = 1 := by
  norm_num [pptWitness, partialTransposeRight, bellPair, outer,
    bellPairVector, singletVector, tensorKet, ketZero, ketOne,
    Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Complex.real_smul]

theorem singlet_not_separable : ¬Separable singlet :=
  positive_pptWitness_not_separable bellPairVector
    (by rw [singlet_has_positive_pptWitness]; norm_num)

theorem bellPair_not_separable : ¬Separable bellPair :=
  positive_pptWitness_not_separable singletVector
    (by rw [bellPair_has_positive_pptWitness]; norm_num)

theorem singlet_marginals :
    partialTraceRight singlet = maximallyMixedQubit /\
      partialTraceLeft singlet = maximallyMixedQubit := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [partialTraceRight, partialTraceLeft, singlet, outer,
      singletVector, tensorKet, ketZero, ketOne, maximallyMixedQubit,
      Matrix.vecMulVec_apply, Fin.sum_univ_two, Complex.real_smul]

theorem bellPair_marginals :
    partialTraceRight bellPair = maximallyMixedQubit /\
      partialTraceLeft bellPair = maximallyMixedQubit := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [partialTraceRight, partialTraceLeft, bellPair, outer,
      bellPairVector, tensorKet, ketZero, ketOne, maximallyMixedQubit,
      Matrix.vecMulVec_apply, Fin.sum_univ_two, Complex.real_smul]

theorem classicalPair_marginals :
    partialTraceRight classicalPair = maximallyMixedQubit /\
      partialTraceLeft classicalPair = maximallyMixedQubit := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [partialTraceRight, partialTraceLeft, classicalPair,
      classicalPairMixture, ProductMixture.matrix, zeroState, oneState, outer,
      ketZero, ketOne, maximallyMixedQubit, Matrix.vecMulVec_apply,
      Fin.sum_univ_two, Complex.real_smul]

theorem maximallyMixedQubit_isDensity : IsDensity maximallyMixedQubit := by
  rw [← singlet_marginals.1]
  exact partialTraceRight_preserves_density singlet_isDensity

theorem classicalPair_not_pure : ¬IsPure classicalPair := by
  intro pure
  have diagonal := congrArg (fun rho : Operator PairBasis => rho (0, 0) (0, 0)) pure.2
  norm_num [classicalPair, classicalPairMixture, ProductMixture.matrix,
    zeroState, oneState, outer, ketZero, ketOne, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Complex.real_smul] at diagonal

theorem maximallyMixedQubit_eq_diagonal :
    maximallyMixedQubit =
      Matrix.diagonal (fun _ : QubitBasis => ((1 / 2 : Real) : Complex)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [maximallyMixedQubit, Matrix.diagonal, Complex.real_smul]

theorem maximallyMixedQubit_entropy :
    vonNeumannEntropy maximallyMixedQubit = Real.log 2 := by
  rw [maximallyMixedQubit_eq_diagonal, vonNeumannEntropy_diagonal]
  norm_num [Fin.sum_univ_two, Real.negMulLog, Real.log_div]
  ring

theorem zeroState_tensor_maximallyMixed_entropy :
    vonNeumannEntropy (zeroState ⊗ₖ maximallyMixedQubit) = Real.log 2 := by
  have diagonal : zeroState ⊗ₖ maximallyMixedQubit = Matrix.diagonal
      (fun index : PairBasis => Complex.ofReal
        (if index.1 = 0 then (1 / 2 : Real) else 0)) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [zeroState, outer, ketZero, maximallyMixedQubit,
        Matrix.diagonal, Matrix.vecMulVec_apply, Complex.real_smul]
  rw [diagonal, vonNeumannEntropy_diagonal]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, Real.negMulLog, Real.log_div]
  ring

theorem maximallyMixed_tensor_zeroState_entropy :
    vonNeumannEntropy (maximallyMixedQubit ⊗ₖ zeroState) = Real.log 2 := by
  have diagonal : maximallyMixedQubit ⊗ₖ zeroState = Matrix.diagonal
      (fun index : PairBasis => Complex.ofReal
        (if index.2 = 0 then (1 / 2 : Real) else 0)) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [zeroState, outer, ketZero, maximallyMixedQubit,
        Matrix.diagonal, Matrix.vecMulVec_apply, Complex.real_smul]
  rw [diagonal, vonNeumannEntropy_diagonal]
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, Real.negMulLog, Real.log_div]
  ring

def classicalPairWeights (index : PairBasis) : Real :=
  if index.1 = index.2 then 1 / 2 else 0

theorem classicalPair_eq_diagonal :
    classicalPair = Matrix.diagonal
      (fun index : PairBasis =>
        Complex.ofReal (classicalPairWeights index)) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [classicalPair, classicalPairMixture, ProductMixture.matrix,
      classicalPairWeights, zeroState, oneState, outer, ketZero, ketOne,
      Matrix.diagonal, Matrix.vecMulVec_apply, Fin.sum_univ_two, Complex.real_smul]

theorem classicalPair_entropy :
    vonNeumannEntropy classicalPair = Real.log 2 := by
  rw [classicalPair_eq_diagonal, vonNeumannEntropy_diagonal]
  norm_num [classicalPairWeights, Fintype.sum_prod_type,
    Fin.sum_univ_two, Real.negMulLog, Real.log_div]
  ring

theorem positive_marginal_entropy_does_not_imply_entanglement :
    IsDensity classicalPair /\ Separable classicalPair /\
      0 < vonNeumannEntropy (partialTraceRight classicalPair) /\
        ¬IsPure classicalPair := by
  refine ⟨classicalPair_isDensity, classicalPair_separable, ?_, classicalPair_not_pure⟩
  rw [classicalPair_marginals.1, maximallyMixedQubit_entropy]
  exact Real.log_pos (by norm_num)

theorem equal_marginals_do_not_determine_separability :
    IsDensity classicalPair /\ IsPure singlet /\
      partialTraceRight classicalPair = partialTraceRight singlet /\
        partialTraceLeft classicalPair = partialTraceLeft singlet /\
          Separable classicalPair /\ ¬Separable singlet := by
  exact ⟨classicalPair_isDensity, singlet_isPure,
    classicalPair_marginals.1.trans singlet_marginals.1.symm,
    classicalPair_marginals.2.trans singlet_marginals.2.symm,
    classicalPair_separable, singlet_not_separable⟩

/-- Classical correlation in the chosen product basis, with genuine joint dependence. -/
def BasisClassicallyCorrelated
    {A : Type uA} {B : Type uB} [Fintype A] [Fintype B]
    (rho : Operator (A × B)) : Prop :=
  IsDensity rho /\ (∀ i j, i ≠ j -> rho i j = 0) /\
    rho ≠ partialTraceRight rho ⊗ₖ partialTraceLeft rho

theorem classicalPair_is_classically_correlated :
    BasisClassicallyCorrelated classicalPair := by
  refine ⟨classicalPair_isDensity, ?_, ?_⟩
  · intro i j distinct
    rw [classicalPair_eq_diagonal, Matrix.diagonal_apply_ne _ distinct]
  · rw [classicalPair_marginals.1, classicalPair_marginals.2]
    intro factorized
    have entry := congrArg (fun rho : Operator PairBasis => rho (0, 0) (0, 0)) factorized
    norm_num [classicalPair_eq_diagonal, classicalPairWeights,
      maximallyMixedQubit, Complex.real_smul] at entry

inductive PairRole where
  | first
  | second
deriving DecidableEq, Repr

/-- An actual parent reduction realizes the general calibrated-witness interface. -/
def pptContext {A : Type uA} {B : Type uB} {C : Type uC}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A]
    (parent : Operator ((A × B) × C)) (testVector : A × B -> Complex) :
    BipartiteEntanglementContext
      (Operator ((A × B) × C)) (Operator ((A × B) × C))
      (Operator (A × B)) PairRole Unit where
  selectedDescription := parent
  selectedParentState := parent
  selectedJointState := partialTraceRight parent
  selectedFirstSubsystem := .first
  selectedSecondSubsystem := .second
  selectedRegime := ()
  validity := { validAt := fun state _ => IsDensity state }
  parentStatePreparedAt := fun state description _ =>
    state = description /\ IsDensity state
  jointStateReducedFromAt := fun joint state firstRole secondRole _ =>
    firstRole = .first /\ secondRole = .second /\ joint = partialTraceRight state
  separableAt := fun joint firstRole secondRole _ =>
    firstRole = .first /\ secondRole = .second /\ Separable joint
  classicallyCorrelatedAt := fun joint firstRole secondRole _ =>
    firstRole = .first /\ secondRole = .second /\ BasisClassicallyCorrelated joint
  jointStatePureAt := fun joint _ => IsPure joint
  witnessCalibrationAt := fun _ firstRole secondRole _ =>
    firstRole = .first /\ secondRole = .second /\
      ∀ joint, Separable joint -> pptWitness testVector joint <= 0
  witnessValue := pptWitness testVector
  firstMarginalEntropy := fun joint => vonNeumannEntropy (partialTraceRight joint)

theorem positive_matrix_witness_establishes_shared_entanglement
    {A : Type uA} {B : Type uB} {C : Type uC}
    [Fintype A] [Fintype B] [Fintype C] [DecidableEq A]
    (parent : Operator ((A × B) × C)) (testVector : A × B -> Complex)
    (density : IsDensity parent)
    (positive : 0 < pptWitness testVector (partialTraceRight parent)) :
    (pptContext parent testVector).EstablishedBipartiteEntanglementAt
      (pptContext parent testVector).selectedModel := by
  apply BipartiteEntanglementContext.applicable_witness_route_establishes_bipartite_entanglement
  refine ⟨rfl, ⟨density, ⟨rfl, density⟩,
    by change PairRole.first ≠ PairRole.second; decide, ⟨rfl, rfl, rfl⟩⟩,
    positive, ⟨⟨rfl, rfl, ?_⟩, ?_⟩⟩
  · intro joint separable
    exact separable_pptWitness_nonpositive testVector separable
  · intro separable
    exact separable_pptWitness_nonpositive testVector separable.2.2

end

end FiniteQuantumState

end PhysicsLogic.Framework
