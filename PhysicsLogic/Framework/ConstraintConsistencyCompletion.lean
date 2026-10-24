import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.Dynamics
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Tactic.NormNum

/-!
# Constraint Consistency Completion

Dirac 1950 and Anderson-Bergmann 1951 independently use the same narrow
constrained-dynamics inference. A selected Hamiltonian evolution and a
declared primary constraint family are not yet a consistent theory. A
paper-local consistency calculation selects a completed family, includes
every primary constraint, and establishes preservation of every completed
constraint under that same evolution.

The shared component does not define a Legendre map, Poisson bracket, first-
or second-class constraint, canonical generator, descriptor bound, or
quantization rule. A reduced boundary readout distinguishes preservation,
first-class or invariant-generator closure, nontrivial constraint-surface
orbits, and physical identification without replacing their paper-local
calculations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe uSystem uState uTime uConstraint uTheory uWorld uDerivation

/--
Proof-free ordinary structure for explaining one consistency completion. It
retains the selected Hamiltonian setup, but no primary-inclusion,
completed-family-preservation, or paper-local derivation output.
-/
structure ConstraintConsistencyConstraint
    (System : Type uSystem)
    (State : Type uState)
    (Time : Type uTime)
    (Constraint : Type uConstraint) where
  system : System
  hamiltonianDynamics :
    PhysicsLogic.Paradigm.Dynamics.Dynamics State Time
  primaryConstraint : Constraint
  primaryConstraintFamily : Constraint -> Prop
  completedConstraintFamily : Constraint -> Prop
  selectedHamiltonianDynamicsAt :
    System -> PhysicsLogic.Paradigm.Dynamics.Dynamics State Time -> Prop
  selectedPrimaryConstraintFamilyAt :
    System -> (Constraint -> Prop) -> Prop
  selectedCompletedConstraintFamilyAt :
    System -> (Constraint -> Prop) -> Prop
  stateForSystem : System -> State -> Prop
  constraintSatisfiedAt : System -> State -> Constraint -> Prop
  contradictoryConsistencyConditionAt :
    System ->
      PhysicsLogic.Paradigm.Dynamics.Dynamics State Time ->
      (Constraint -> Prop) -> Prop

/--
Source-sensitive refinement of the ordinary selected Hamiltonian constraint.
It adds one typed paper-local derivation without making provenance part of
ordinary physical explanation.
-/
structure ConstraintConsistencySourceConstraint
    (System : Type uSystem)
    (State : Type uState)
    (Time : Type uTime)
    (Constraint : Type uConstraint)
    (Derivation : Type uDerivation) where
  consistencyConstraint :
    ConstraintConsistencyConstraint System State Time Constraint
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The output-side phenomenon: every primary constraint belongs to the completed
family and every completed constraint is preserved by the selected dynamics.
-/
structure CompletedConstraintConsistencyPhenomenon
    (System : Type uSystem)
    (State : Type uState)
    (Time : Type uTime)
    (Constraint : Type uConstraint) where
  system : System
  hamiltonianDynamics :
    PhysicsLogic.Paradigm.Dynamics.Dynamics State Time
  primaryConstraintFamily : Constraint -> Prop
  completedConstraintFamily : Constraint -> Prop
  stateForSystem : System -> State -> Prop
  constraintSatisfiedAt : System -> State -> Constraint -> Prop

/-!
The proof-free model retains five selected physical data components and all
six relation families used by the consistency route. It stores no proof of
selection, noncontradiction, inclusion, preservation, or completion.
-/
structure ConstraintConsistencyCalculationModel
    (System : Type uSystem)
    (State : Type uState)
    (Time : Type uTime)
    (Constraint : Type uConstraint) where
  system : System
  hamiltonianDynamics :
    PhysicsLogic.Paradigm.Dynamics.Dynamics State Time
  primaryConstraint : Constraint
  primaryConstraintFamily : Constraint -> Prop
  completedConstraintFamily : Constraint -> Prop
  selectedHamiltonianDynamicsAt :
    System -> PhysicsLogic.Paradigm.Dynamics.Dynamics State Time -> Prop
  selectedPrimaryConstraintFamilyAt :
    System -> (Constraint -> Prop) -> Prop
  selectedCompletedConstraintFamilyAt :
    System -> (Constraint -> Prop) -> Prop
  stateForSystem : System -> State -> Prop
  constraintSatisfiedAt : System -> State -> Constraint -> Prop
  contradictoryConsistencyConditionAt :
    System ->
      PhysicsLogic.Paradigm.Dynamics.Dynamics State Time ->
      (Constraint -> Prop) -> Prop

/--
A reduced value readout for the boundary between constraint consistency and
gauge interpretation. It retains the selected system and constraint, an
actual preservation transition, two candidate orbit points, constraint
values at all four points, a bracket residual, an independent-generator
count, orbit dimension, and the residual in physical identification.
-/
structure ConstraintGaugeBoundaryReadout
    (System : Type uSystem)
    (State : Type uState)
    (Time : Type uTime)
    (Constraint : Type uConstraint) where
  system : System
  selectedConstraint : Constraint
  initialState : State
  finalState : State
  preservationTime : Time
  firstGaugeRelatedState : State
  secondGaugeRelatedState : State
  initialConstraintValue : Int
  finalConstraintValue : Int
  firstGaugeConstraintValue : Int
  secondGaugeConstraintValue : Int
  completedConstraintCount : Nat
  preservationStepCount : Nat
  constraintBracketResidual : Int
  independentGaugeGeneratorCount : Nat
  gaugeOrbitDimension : Nat
  physicalIdentificationResidual : Int

namespace ConstraintGaugeBoundaryReadout

variable
  {System : Type uSystem}
  {State : Type uState}
  {Time : Type uTime}
  {Constraint : Type uConstraint}

def HasCompletedPreservedConstraintAt
    (readout : ConstraintGaugeBoundaryReadout System State Time Constraint) :
    Prop :=
  0 < readout.completedConstraintCount /\
    0 < readout.preservationStepCount /\
      readout.initialConstraintValue = 0 /\
        readout.finalConstraintValue = 0

def HasFirstClassGeneratorClosureAt
    (readout : ConstraintGaugeBoundaryReadout System State Time Constraint) :
    Prop :=
  0 < readout.independentGaugeGeneratorCount /\
    readout.constraintBracketResidual = 0

def HasConstraintSurfaceGaugeOrbitAt
    (readout : ConstraintGaugeBoundaryReadout System State Time Constraint) :
    Prop :=
  readout.HasFirstClassGeneratorClosureAt /\
    readout.firstGaugeRelatedState ≠ readout.secondGaugeRelatedState /\
      readout.firstGaugeConstraintValue = 0 /\
        readout.secondGaugeConstraintValue = 0 /\
          0 < readout.gaugeOrbitDimension

def HasPhysicalGaugeIdentificationAt
    (readout : ConstraintGaugeBoundaryReadout System State Time Constraint) :
    Prop :=
  readout.HasConstraintSurfaceGaugeOrbitAt /\
    readout.physicalIdentificationResidual = 0

end ConstraintGaugeBoundaryReadout

namespace ConstraintConsistencyCalculationModel

variable
  {System : Type uSystem}
  {State : Type uState}
  {Time : Type uTime}
  {Constraint : Type uConstraint}

/--
The boundary readout describes the same selected system and primary member as
the consistency model. Its preservation transition is an actual model
transition, every retained state belongs to the system, the selected member
belongs to the completed family, and each numerical zero is equivalent to
the model's pointwise constraint-satisfaction predicate.
-/
def MatchesConstraintConsistencyModelAt
    (readout : ConstraintGaugeBoundaryReadout System State Time Constraint)
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint) :
    Prop :=
  readout.system = model.system /\
    readout.selectedConstraint = model.primaryConstraint /\
      model.completedConstraintFamily readout.selectedConstraint /\
        model.stateForSystem model.system readout.initialState /\
          model.stateForSystem model.system readout.finalState /\
            model.stateForSystem model.system
                readout.firstGaugeRelatedState /\
              model.stateForSystem model.system
                  readout.secondGaugeRelatedState /\
                model.hamiltonianDynamics.evolves
                    readout.preservationTime readout.initialState
                      readout.finalState /\
                  (model.constraintSatisfiedAt model.system
                      readout.initialState readout.selectedConstraint <->
                    readout.initialConstraintValue = 0) /\
                    (model.constraintSatisfiedAt model.system
                        readout.finalState readout.selectedConstraint <->
                      readout.finalConstraintValue = 0) /\
                      (model.constraintSatisfiedAt model.system
                          readout.firstGaugeRelatedState
                            readout.selectedConstraint <->
                        readout.firstGaugeConstraintValue = 0) /\
                        (model.constraintSatisfiedAt model.system
                            readout.secondGaugeRelatedState
                              readout.selectedConstraint <->
                          readout.secondGaugeConstraintValue = 0)

/--
The model-native stopping point of consistency completion. It requires the
selected dynamics and both constraint families, an actual selected primary
constraint, no contradictory condition, inclusion of every primary
constraint, and preservation of every completed constraint under the selected
evolution. It does not identify constraints as gauge or classify them.
-/
def NonvacuousConstraintConsistencyCompletionAt
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint) :
    Prop :=
  model.selectedHamiltonianDynamicsAt
      model.system model.hamiltonianDynamics /\
    model.selectedPrimaryConstraintFamilyAt
        model.system model.primaryConstraintFamily /\
      model.selectedCompletedConstraintFamilyAt
          model.system model.completedConstraintFamily /\
        model.primaryConstraintFamily model.primaryConstraint /\
          ¬(model.contradictoryConsistencyConditionAt
            model.system model.hamiltonianDynamics
              model.primaryConstraintFamily) /\
            (forall constraint,
              model.primaryConstraintFamily constraint ->
                model.completedConstraintFamily constraint) /\
              forall constraint,
                model.completedConstraintFamily constraint ->
                  forall time initial final,
                    model.stateForSystem model.system initial ->
                      model.stateForSystem model.system final ->
                        model.hamiltonianDynamics.evolves time initial final ->
                          model.constraintSatisfiedAt
                              model.system initial constraint ->
                            model.constraintSatisfiedAt
                              model.system final constraint

end ConstraintConsistencyCalculationModel

structure ConstraintConsistencyTheory
    (Theory : Type uTheory)
    (System : Type uSystem)
    (State : Type uState)
    (Time : Type uTime)
    (Constraint : Type uConstraint) where
  theory : Theory
  model :
    ConstraintConsistencyCalculationModel System State Time Constraint

structure ConstraintConsistencyWorld
    (World : Type uWorld)
    (System : Type uSystem)
    (State : Type uState)
    (Time : Type uTime)
    (Constraint : Type uConstraint) where
  world : World
  model :
    ConstraintConsistencyCalculationModel System State Time Constraint

inductive ConstraintConsistencyClaim where
  | selectedConstraintConsistencySemantics
  | selectedDynamicsAndConstraintFamilies
  | selectedPrimaryConstraint
  | selectedHamiltonianPrimarySetup
  | contradictoryConditionExcluded
  | completionCalculation
  | primaryConstraintsIncluded
  | completedConstraintFamilyPreserved
  | selectedPrimaryConstraintCompletedAndPreserved
  | nonvacuousConstraintConsistencyCompletion
deriving DecidableEq, Repr

structure ConstraintConsistencyInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (System : Type uSystem)
    (State : Type uState)
    (Time : Type uTime)
    (Constraint : Type uConstraint) where
  theoryUsesConstraintModel :
    Theory ->
      ConstraintConsistencyCalculationModel System State Time Constraint ->
      Prop
  constraintModelRepresentsWorld :
    ConstraintConsistencyCalculationModel System State Time Constraint ->
      World -> Prop
  theoryClaim :
    Theory ->
      ConstraintConsistencyCalculationModel System State Time Constraint ->
      ConstraintConsistencyClaim -> Prop
  physicalClaim :
    World ->
      ConstraintConsistencyCalculationModel System State Time Constraint ->
      ConstraintConsistencyClaim -> Prop

def constraintConsistencyTheoryAt
    {Theory : Type uTheory}
    {System : Type uSystem}
    {State : Type uState}
    {Time : Type uTime}
    {Constraint : Type uConstraint}
    (theory : Theory)
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint) :
    ConstraintConsistencyTheory Theory System State Time Constraint :=
  ⟨theory, model⟩

def constraintConsistencyWorldAt
    {World : Type uWorld}
    {System : Type uSystem}
    {State : Type uState}
    {Time : Type uTime}
    {Constraint : Type uConstraint}
    (world : World)
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint) :
    ConstraintConsistencyWorld World System State Time Constraint :=
  ⟨world, model⟩

structure ConstraintConsistencyCompletionContext
    (System : Type uSystem)
    (State : Type uState)
    (Time : Type uTime)
    (Constraint : Type uConstraint) where
  selectedSystem : System
  selectedHamiltonianDynamics :
    PhysicsLogic.Paradigm.Dynamics.Dynamics State Time
  selectedPrimaryConstraint : Constraint
  selectedPrimaryConstraintFamily : Constraint -> Prop
  selectedCompletedConstraintFamily : Constraint -> Prop
  selectedHamiltonianDynamicsAt :
    System -> PhysicsLogic.Paradigm.Dynamics.Dynamics State Time -> Prop
  selectedPrimaryConstraintFamilyAt :
    System -> (Constraint -> Prop) -> Prop
  selectedCompletedConstraintFamilyAt :
    System -> (Constraint -> Prop) -> Prop
  stateForSystem : System -> State -> Prop
  constraintSatisfiedAt : System -> State -> Constraint -> Prop
  contradictoryConsistencyConditionAt :
    System ->
      PhysicsLogic.Paradigm.Dynamics.Dynamics State Time ->
      (Constraint -> Prop) -> Prop

namespace ConstraintConsistencyCompletionContext

variable
  {System : Type uSystem}
  {State : Type uState}
  {Time : Type uTime}
  {Constraint : Type uConstraint}
  (context :
    ConstraintConsistencyCompletionContext System State Time Constraint)

def modelAt
    (system : System)
    (hamiltonianDynamics :
      PhysicsLogic.Paradigm.Dynamics.Dynamics State Time)
    (primaryConstraint : Constraint)
    (primaryConstraintFamily completedConstraintFamily : Constraint -> Prop) :
    ConstraintConsistencyCalculationModel System State Time Constraint where
  system := system
  hamiltonianDynamics := hamiltonianDynamics
  primaryConstraint := primaryConstraint
  primaryConstraintFamily := primaryConstraintFamily
  completedConstraintFamily := completedConstraintFamily
  selectedHamiltonianDynamicsAt := context.selectedHamiltonianDynamicsAt
  selectedPrimaryConstraintFamilyAt :=
    context.selectedPrimaryConstraintFamilyAt
  selectedCompletedConstraintFamilyAt :=
    context.selectedCompletedConstraintFamilyAt
  stateForSystem := context.stateForSystem
  constraintSatisfiedAt := context.constraintSatisfiedAt
  contradictoryConsistencyConditionAt :=
    context.contradictoryConsistencyConditionAt

def calculationModel :
    ConstraintConsistencyCalculationModel System State Time Constraint :=
  context.modelAt context.selectedSystem context.selectedHamiltonianDynamics
    context.selectedPrimaryConstraint context.selectedPrimaryConstraintFamily
      context.selectedCompletedConstraintFamily

/-- The exact ordinary consistency constraint selected by one model. -/
def selectedConstraintConsistencyConstraint
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint) :
    ConstraintConsistencyConstraint System State Time Constraint where
  system := model.system
  hamiltonianDynamics := model.hamiltonianDynamics
  primaryConstraint := model.primaryConstraint
  primaryConstraintFamily := model.primaryConstraintFamily
  completedConstraintFamily := model.completedConstraintFamily
  selectedHamiltonianDynamicsAt := model.selectedHamiltonianDynamicsAt
  selectedPrimaryConstraintFamilyAt :=
    model.selectedPrimaryConstraintFamilyAt
  selectedCompletedConstraintFamilyAt :=
    model.selectedCompletedConstraintFamilyAt
  stateForSystem := model.stateForSystem
  constraintSatisfiedAt := model.constraintSatisfiedAt
  contradictoryConsistencyConditionAt :=
    model.contradictoryConsistencyConditionAt

/-- The exact source-sensitive consistency constraint selected by one model. -/
def selectedConstraintConsistencySourceConstraint
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    ConstraintConsistencySourceConstraint
      System State Time Constraint Derivation where
  consistencyConstraint := selectedConstraintConsistencyConstraint model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact output-side completion phenomenon selected by one model. -/
def selectedCompletedConstraintConsistencyPhenomenon
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint) :
    CompletedConstraintConsistencyPhenomenon
      System State Time Constraint where
  system := model.system
  hamiltonianDynamics := model.hamiltonianDynamics
  primaryConstraintFamily := model.primaryConstraintFamily
  completedConstraintFamily := model.completedConstraintFamily
  stateForSystem := model.stateForSystem
  constraintSatisfiedAt := model.constraintSatisfiedAt

def SelectedConstraintConsistencySemanticsAt
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint) :
    Prop :=
  model = context.calculationModel

def ModelSelectedDynamicsAndConstraintFamiliesAt
    (_context :
      ConstraintConsistencyCompletionContext System State Time Constraint)
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint) :
    Prop :=
  model.selectedHamiltonianDynamicsAt
      model.system model.hamiltonianDynamics /\
    model.selectedPrimaryConstraintFamilyAt
        model.system model.primaryConstraintFamily /\
      model.selectedCompletedConstraintFamilyAt
        model.system model.completedConstraintFamily

def SelectedDynamicsAndConstraintFamiliesAt
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint) :
    Prop :=
  context.SelectedConstraintConsistencySemanticsAt model /\
    context.ModelSelectedDynamicsAndConstraintFamiliesAt model

def ConstraintPreservedAt
    (_context :
      ConstraintConsistencyCompletionContext System State Time Constraint)
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint)
    (constraint : Constraint) : Prop :=
  forall time initial final,
    model.stateForSystem model.system initial ->
      model.stateForSystem model.system final ->
        model.hamiltonianDynamics.evolves time initial final ->
          model.constraintSatisfiedAt model.system initial constraint ->
            model.constraintSatisfiedAt model.system final constraint

def ModelPrimaryConstraintSetupAt
    (_context :
      ConstraintConsistencyCompletionContext System State Time Constraint)
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint) :
    Prop :=
  _context.ModelSelectedDynamicsAndConstraintFamiliesAt model /\
    model.primaryConstraintFamily model.primaryConstraint

def PrimaryConstraintSetupAt
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint) :
    Prop :=
  context.SelectedConstraintConsistencySemanticsAt model /\
    context.ModelPrimaryConstraintSetupAt model

/-- The context-owned primary constraint is an actual member of the family. -/
def SelectedPrimaryConstraintAt
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint) :
    Prop :=
  context.SelectedConstraintConsistencySemanticsAt model /\
    model.primaryConstraintFamily model.primaryConstraint

def NoContradictoryConsistencyConditionAt
    (_context :
      ConstraintConsistencyCompletionContext System State Time Constraint)
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint) :
    Prop :=
  ¬(model.contradictoryConsistencyConditionAt
    model.system model.hamiltonianDynamics model.primaryConstraintFamily)

/--
The exact pre-output setup shared by the source adapters. It selects the
Hamiltonian dynamics and both constraint families, exhibits an actual primary
constraint, and excludes the contradictory branch. It assumes no inclusion,
preservation, completion calculation, or established result.
-/
def SelectedConstraintConsistencySetupAt
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint) :
    Prop :=
  context.PrimaryConstraintSetupAt model /\
    context.NoContradictoryConsistencyConditionAt model

def PrimaryConstraintsIncludedAt
    (_context :
      ConstraintConsistencyCompletionContext System State Time Constraint)
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint) :
    Prop :=
  forall constraint,
    model.primaryConstraintFamily constraint ->
      model.completedConstraintFamily constraint

def CompletedConstraintFamilyPreservedAt
    (_context :
      ConstraintConsistencyCompletionContext System State Time Constraint)
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint) :
    Prop :=
  forall constraint,
    model.completedConstraintFamily constraint ->
      _context.ConstraintPreservedAt model constraint

/-- Direct occurrence of the selected inclusion-and-preservation output. -/
def SelectedCompletedConstraintConsistencyPhenomenonAt
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint) :
    Prop :=
  context.PrimaryConstraintsIncludedAt model /\
    context.CompletedConstraintFamilyPreservedAt model

def ConsistencyCompletionCalculationAt
    (_context :
      ConstraintConsistencyCompletionContext System State Time Constraint)
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint) :
    Prop :=
  _context.ModelPrimaryConstraintSetupAt model ->
    _context.NoContradictoryConsistencyConditionAt model ->
      _context.PrimaryConstraintsIncludedAt model /\
        _context.CompletedConstraintFamilyPreservedAt model

def ConstraintConsistencyRouteApplicableAt
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint) :
    Prop :=
  context.PrimaryConstraintSetupAt model /\
    context.NoContradictoryConsistencyConditionAt model /\
      context.ConsistencyCompletionCalculationAt model

/-!
The complete noncontradictory consistency route is the ordinary explanatory
constraint. Inclusion and preservation outputs are not explanatory premises,
and paper provenance is retained only by the source-sensitive refinement
below. An established endpoint is not an explanatory premise.
-/
def toStructuralExplanationContext
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint) :
    StructuralExplanationContext
      (ConstraintConsistencyCalculationModel
        System State Time Constraint)
      (ConstraintConsistencyConstraint System State Time Constraint)
      (CompletedConstraintConsistencyPhenomenon
        System State Time Constraint)
      System where
  satisfies := fun candidate constraint system =>
    candidate = model /\
      constraint = selectedConstraintConsistencyConstraint model /\
        system = model.system /\
          context.ConstraintConsistencyRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon system =>
    candidate = model /\
      phenomenon =
          selectedCompletedConstraintConsistencyPhenomenon model /\
        system = model.system /\
          context.SelectedCompletedConstraintConsistencyPhenomenonAt candidate

/-- Ordinary route explanation of the selected completed-family phenomenon. -/
def DirectStructuralConstraintConsistencyCompletionExplanationAt
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint) :
    Prop :=
  (context.toStructuralExplanationContext model)
    |>.StructurallyExplains model
      (selectedCompletedConstraintConsistencyPhenomenon model)
        model.system

def toSourceSensitiveStructuralExplanationContext
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (ConstraintConsistencyCalculationModel
        System State Time Constraint)
      (ConstraintConsistencySourceConstraint
        System State Time Constraint Derivation)
      (CompletedConstraintConsistencyPhenomenon
        System State Time Constraint)
      System where
  satisfies := fun candidate constraint system =>
    candidate = model /\
      constraint =
          selectedConstraintConsistencySourceConstraint model
            sourceDerivation derivationObtains /\
        system = model.system /\
          derivationObtains sourceDerivation /\
            (context.toStructuralExplanationContext model).satisfies
              candidate (selectedConstraintConsistencyConstraint model) system
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- Source-sensitive explanation of the selected completed-family phenomenon. -/
def DirectSourceStructuralConstraintConsistencyCompletionExplanationAt
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      (selectedCompletedConstraintConsistencyPhenomenon model)
        model.system

def EstablishedConstraintConsistencyAt
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint) :
    Prop :=
  context.SelectedConstraintConsistencySemanticsAt model /\
    model.NonvacuousConstraintConsistencyCompletionAt

/--
The selected primary constraint survives as a concrete member of the completed
family and is preserved by the selected Hamiltonian evolution.
-/
def SelectedPrimaryConstraintCompletedAndPreservedAt
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint) :
    Prop :=
  model.primaryConstraintFamily model.primaryConstraint /\
    model.completedConstraintFamily model.primaryConstraint /\
      context.ConstraintPreservedAt model model.primaryConstraint

def ConstraintConsistencyClaimHoldsAt
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint) :
    ConstraintConsistencyClaim -> Prop
  | .selectedConstraintConsistencySemantics =>
      context.SelectedConstraintConsistencySemanticsAt model
  | .selectedDynamicsAndConstraintFamilies =>
      context.SelectedDynamicsAndConstraintFamiliesAt model
  | .selectedPrimaryConstraint =>
      context.SelectedPrimaryConstraintAt model
  | .selectedHamiltonianPrimarySetup =>
      context.PrimaryConstraintSetupAt model
  | .contradictoryConditionExcluded =>
      context.NoContradictoryConsistencyConditionAt model
  | .completionCalculation =>
      context.ConsistencyCompletionCalculationAt model
  | .primaryConstraintsIncluded =>
      context.PrimaryConstraintsIncludedAt model
  | .completedConstraintFamilyPreserved =>
      context.CompletedConstraintFamilyPreservedAt model
  | .selectedPrimaryConstraintCompletedAndPreserved =>
      context.SelectedPrimaryConstraintCompletedAndPreservedAt model
  | .nonvacuousConstraintConsistencyCompletion =>
      model.NonvacuousConstraintConsistencyCompletionAt

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ConstraintConsistencyInterpretation
        Theory World System State Time Constraint) :
    TheoryModelContext
      (ConstraintConsistencyWorld World System State Time Constraint)
      (ConstraintConsistencyTheory Theory System State Time Constraint)
      (ConstraintConsistencyCalculationModel System State Time Constraint)
      ConstraintConsistencyClaim Unit where
  modelOf model theory :=
    theory.model = model /\
      context.SelectedConstraintConsistencySetupAt model /\
        interpretation.theoryUsesConstraintModel theory.theory model
  represents model world _scope :=
    world.model = model /\
      context.SelectedConstraintConsistencySetupAt model /\
        interpretation.constraintModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.ConstraintConsistencyClaimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesConstraintModel theory.theory theory.model /\
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.constraintModelRepresentsWorld world.model world.world /\
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ConstraintConsistencyInterpretation
        Theory World System State Time Constraint)
    (theory : Theory)
    (world : World)
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint) :
    Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (constraintConsistencyTheoryAt theory model) () /\
    semantics.ModelConclusionsAreWorldSound
      model (constraintConsistencyWorldAt world model) ()

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ConstraintConsistencyInterpretation
        Theory World System State Time Constraint)
    {theory : Theory}
    {world : World}
    {model :
      ConstraintConsistencyCalculationModel System State Time Constraint}
    (selectedSetup : context.SelectedConstraintConsistencySetupAt model)
    (theoryUse : interpretation.theoryUsesConstraintModel theory model)
    (worldRepresentation :
      interpretation.constraintModelRepresentsWorld model world)
    (theoryTransfer :
      forall claim,
        context.ConstraintConsistencyClaimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      forall claim,
        context.ConstraintConsistencyClaimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, worldTransfer claim modelConclusion⟩

theorem theory_model_grounding_exposes_selected_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ConstraintConsistencyInterpretation
        Theory World System State Time Constraint}
    {theory : Theory}
    {world : World}
    {model :
      ConstraintConsistencyCalculationModel System State Time Constraint}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedConstraintConsistencySetupAt model :=
  grounding.1.1.2.1

def TheoryModelGroundedConstraintConsistencyAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ConstraintConsistencyInterpretation
        Theory World System State Time Constraint)
    (theory : Theory)
    (world : World)
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint) :
    Prop :=
  context.EstablishedConstraintConsistencyAt model /\
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_and_calculation_make_consistency_route_applicable
    {model :
      ConstraintConsistencyCalculationModel System State Time Constraint}
    (setup : context.PrimaryConstraintSetupAt model)
    (noContradiction :
      context.NoContradictoryConsistencyConditionAt model)
    (calculation : context.ConsistencyCompletionCalculationAt model) :
    context.ConstraintConsistencyRouteApplicableAt model :=
  ⟨setup, noContradiction, calculation⟩

theorem applicable_route_establishes_constraint_consistency
    {model :
      ConstraintConsistencyCalculationModel System State Time Constraint}
    (applicable : context.ConstraintConsistencyRouteApplicableAt model) :
    context.EstablishedConstraintConsistencyAt model := by
  rcases applicable with
    ⟨⟨selected, ⟨selectedRelations, primary⟩⟩,
      noContradiction, calculation⟩
  have completed := calculation ⟨selectedRelations, primary⟩ noContradiction
  rcases selectedRelations with
    ⟨selectedDynamics, selectedPrimaryFamily, selectedCompletedFamily⟩
  exact
    ⟨selected, selectedDynamics, selectedPrimaryFamily,
      selectedCompletedFamily, primary, noContradiction,
      completed.1, completed.2⟩

/--
The complete route directly exhibits inclusion and preservation without
passing through the established output-led endpoint.
-/
theorem applicable_route_exhibits_completed_constraint_consistency_phenomenon
    {model :
      ConstraintConsistencyCalculationModel System State Time Constraint}
    (applicable : context.ConstraintConsistencyRouteApplicableAt model) :
    context.SelectedCompletedConstraintConsistencyPhenomenonAt model := by
  rcases applicable with ⟨setup, noContradiction, calculation⟩
  exact calculation setup.2 noContradiction

/--
The applicable consistency route yields ordinary structural explanation
without consuming the established shared endpoint.
-/
theorem
    applicable_route_realizes_structural_constraint_consistency_completion
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint)
    (applicable : context.ConstraintConsistencyRouteApplicableAt model) :
    context.DirectStructuralConstraintConsistencyCompletionExplanationAt
      model := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toStructuralExplanationContext model)
      model (selectedConstraintConsistencyConstraint model)
      (selectedCompletedConstraintConsistencyPhenomenon model)
        model.system
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨selectedCandidate, _selectedConstraint, _selectedSystem,
        candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_completed_constraint_consistency_phenomenon
            candidateRoute⟩

/--
An independently realized paper-local derivation and applicable consistency
route yield source-sensitive explanation without consuming the endpoint.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_constraint_consistency_completion
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.ConstraintConsistencyRouteApplicableAt model) :
    context.DirectSourceStructuralConstraintConsistencyCompletionExplanationAt
      model sourceDerivation derivationObtains := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toSourceSensitiveStructuralExplanationContext
        model sourceDerivation derivationObtains)
      model
      (selectedConstraintConsistencySourceConstraint model
        sourceDerivation derivationObtains)
      (selectedCompletedConstraintConsistencyPhenomenon model)
        model.system
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨selectedCandidate, _sourceConstraint, _sourceSystem,
        _sourceRealized, _sameCandidate, _ordinaryConstraint,
          _ordinarySystem, candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_completed_constraint_consistency_phenomenon
            candidateRoute⟩

/-- Source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_constraint_consistency_completion_explanation_exposes_derivation
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralConstraintConsistencyCompletionExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary explanation. -/
theorem
    source_structural_constraint_consistency_completion_explanation_entails_ordinary_explanation
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralConstraintConsistencyCompletionExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralConstraintConsistencyCompletionExplanationAt
      model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies := satisfies.2.2.2.2
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toStructuralExplanationContext model)
      model (selectedConstraintConsistencyConstraint model)
      (selectedCompletedConstraintConsistencyPhenomenon model)
        model.system
  · exact ordinarySatisfies
  · intro candidate candidateSatisfies
    rcases candidateSatisfies with
      ⟨selectedCandidate, _constraint, _system, candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_completed_constraint_consistency_phenomenon
            candidateRoute⟩

/-- Structural explanation entails the selected completion phenomenon. -/
theorem
    structural_explanation_entails_completed_constraint_consistency_phenomenon
    (model :
      ConstraintConsistencyCalculationModel System State Time Constraint)
    (explanation :
      context.DirectStructuralConstraintConsistencyCompletionExplanationAt
        model) :
    context.SelectedCompletedConstraintConsistencyPhenomenonAt model := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model (selectedCompletedConstraintConsistencyPhenomenon model)
        model.system explanation
  exact obtains.2.2.2

theorem established_consistency_iff_selected_nonvacuous_semantics
    {model :
      ConstraintConsistencyCalculationModel System State Time Constraint} :
    context.EstablishedConstraintConsistencyAt model ↔
      context.SelectedConstraintConsistencySemanticsAt model /\
        model.NonvacuousConstraintConsistencyCompletionAt :=
  Iff.rfl

theorem established_consistency_exhibits_nonvacuous_constraint_consistency_completion
    {model :
      ConstraintConsistencyCalculationModel System State Time Constraint}
    (established : context.EstablishedConstraintConsistencyAt model) :
    model.NonvacuousConstraintConsistencyCompletionAt :=
  established.2

theorem established_consistency_exposes_selected_semantics
    {model :
      ConstraintConsistencyCalculationModel System State Time Constraint}
    (established : context.EstablishedConstraintConsistencyAt model) :
    context.SelectedConstraintConsistencySemanticsAt model :=
  established.1

theorem established_consistency_exposes_selected_dynamics_and_families
    {model :
      ConstraintConsistencyCalculationModel System State Time Constraint}
    (established : context.EstablishedConstraintConsistencyAt model) :
    context.SelectedDynamicsAndConstraintFamiliesAt model :=
  ⟨established.1, established.2.1, established.2.2.1,
    established.2.2.2.1⟩

theorem established_consistency_exposes_complete_setup
    {model :
      ConstraintConsistencyCalculationModel System State Time Constraint}
    (established : context.EstablishedConstraintConsistencyAt model) :
    context.PrimaryConstraintSetupAt model := by
  exact
    ⟨established.1,
      ⟨⟨established.2.1, established.2.2.1,
        established.2.2.2.1⟩,
        established.2.2.2.2.1⟩⟩

theorem established_consistency_exposes_selected_primary_constraint
    {model :
      ConstraintConsistencyCalculationModel System State Time Constraint}
    (established : context.EstablishedConstraintConsistencyAt model) :
    context.SelectedPrimaryConstraintAt model :=
  ⟨established.1, established.2.2.2.2.1⟩

theorem established_consistency_exposes_no_contradictory_condition
    {model :
      ConstraintConsistencyCalculationModel System State Time Constraint}
    (established : context.EstablishedConstraintConsistencyAt model) :
    context.NoContradictoryConsistencyConditionAt model :=
  established.2.2.2.2.2.1

theorem established_consistency_exposes_completion_calculation
    {model :
      ConstraintConsistencyCalculationModel System State Time Constraint}
    (established : context.EstablishedConstraintConsistencyAt model) :
    context.ConsistencyCompletionCalculationAt model := by
  intro _setup _noContradiction
  exact ⟨established.2.2.2.2.2.2.1, established.2.2.2.2.2.2.2⟩

theorem established_consistency_includes_every_primary_constraint
    {model :
      ConstraintConsistencyCalculationModel System State Time Constraint}
    (established : context.EstablishedConstraintConsistencyAt model) :
    context.PrimaryConstraintsIncludedAt model :=
  established.2.2.2.2.2.2.1

theorem established_consistency_preserves_every_completed_constraint
    {model :
      ConstraintConsistencyCalculationModel System State Time Constraint}
    (established : context.EstablishedConstraintConsistencyAt model) :
    context.CompletedConstraintFamilyPreservedAt model :=
  established.2.2.2.2.2.2.2

theorem established_consistency_completes_and_preserves_selected_primary_constraint
    {model :
      ConstraintConsistencyCalculationModel System State Time Constraint}
    (established : context.EstablishedConstraintConsistencyAt model) :
    context.SelectedPrimaryConstraintCompletedAndPreservedAt model := by
  have primary : model.primaryConstraintFamily model.primaryConstraint :=
    established.2.2.2.2.1
  have completed :
      model.completedConstraintFamily model.primaryConstraint :=
    established.2.2.2.2.2.2.1 model.primaryConstraint primary
  exact
    ⟨primary, completed,
      established.2.2.2.2.2.2.2 model.primaryConstraint completed⟩

theorem established_consistency_exposes_complete_route
    {model :
      ConstraintConsistencyCalculationModel System State Time Constraint}
    (established : context.EstablishedConstraintConsistencyAt model) :
    context.ConstraintConsistencyRouteApplicableAt model :=
  ⟨context.established_consistency_exposes_complete_setup established,
    context.established_consistency_exposes_no_contradictory_condition established,
    context.established_consistency_exposes_completion_calculation established⟩

theorem established_consistency_realizes_every_shared_claim
    {model :
      ConstraintConsistencyCalculationModel System State Time Constraint}
    (established : context.EstablishedConstraintConsistencyAt model) :
    forall claim,
    context.ConstraintConsistencyClaimHoldsAt model claim := by
  have setup :=
    context.established_consistency_exposes_complete_setup established
  have noContradiction :=
    context.established_consistency_exposes_no_contradictory_condition established
  have calculation :=
    context.established_consistency_exposes_completion_calculation established
  intro claim
  cases claim with
  | selectedConstraintConsistencySemantics => exact established.1
  | selectedDynamicsAndConstraintFamilies =>
      exact context.established_consistency_exposes_selected_dynamics_and_families established
  | selectedPrimaryConstraint =>
      exact context.established_consistency_exposes_selected_primary_constraint established
  | selectedHamiltonianPrimarySetup => exact setup
  | contradictoryConditionExcluded => exact noContradiction
  | completionCalculation => exact calculation
  | primaryConstraintsIncluded =>
      exact context.established_consistency_includes_every_primary_constraint established
  | completedConstraintFamilyPreserved =>
      exact context.established_consistency_preserves_every_completed_constraint established
  | selectedPrimaryConstraintCompletedAndPreserved =>
      exact
        context.established_consistency_completes_and_preserves_selected_primary_constraint
          established
  | nonvacuousConstraintConsistencyCompletion =>
      exact context
        |>.established_consistency_exhibits_nonvacuous_constraint_consistency_completion
          established

theorem established_consistency_and_grounding_establish_theory_model_grounded_consistency
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ConstraintConsistencyInterpretation
        Theory World System State Time Constraint)
    {theory : Theory}
    {world : World}
    {model :
      ConstraintConsistencyCalculationModel System State Time Constraint}
    (established : context.EstablishedConstraintConsistencyAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedConstraintConsistencyAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_consistency_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ConstraintConsistencyInterpretation
        Theory World System State Time Constraint}
    {theory : Theory}
    {world : World}
    {model :
      ConstraintConsistencyCalculationModel System State Time Constraint}
    (grounded :
      context.TheoryModelGroundedConstraintConsistencyAt
        interpretation theory world model) :
    context.ConstraintConsistencyRouteApplicableAt model :=
  context.established_consistency_exposes_complete_route grounded.1

theorem grounded_consistency_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ConstraintConsistencyInterpretation
        Theory World System State Time Constraint}
    {theory : Theory}
    {world : World}
    {model :
      ConstraintConsistencyCalculationModel System State Time Constraint}
    (grounded :
      context.TheoryModelGroundedConstraintConsistencyAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_consistency_transfers_complete_route_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ConstraintConsistencyInterpretation
        Theory World System State Time Constraint}
    {theory : Theory}
    {world : World}
    {model :
      ConstraintConsistencyCalculationModel System State Time Constraint}
    (grounded :
      context.TheoryModelGroundedConstraintConsistencyAt
        interpretation theory world model) :
    forall claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (constraintConsistencyTheoryAt theory model) claim () /\
        (context.toTheoryModelContext interpretation).trueIn
          (constraintConsistencyWorldAt world model) claim () := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    context.established_consistency_realizes_every_shared_claim
      grounded.1 claim
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (constraintConsistencyTheoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (constraintConsistencyWorldAt world model)
        claim () modelConclusion grounded.2.2⟩

namespace Countermodels

inductive TestState where
  | initial
  | final
deriving DecidableEq, Repr

inductive TestConstraint where
  | primary
  | generated
deriving DecidableEq, Repr

def primaryOnly (constraint : TestConstraint) : Prop :=
  constraint = .primary

def allConstraints (_constraint : TestConstraint) : Prop := True

def noConstraints (_constraint : TestConstraint) : Prop := False

def initialToFinalDynamics :
    PhysicsLogic.Paradigm.Dynamics.Dynamics TestState Unit where
  evolves := fun _ initialState finalState =>
    initialState = .initial /\ finalState = .final

def identityDynamics :
    PhysicsLogic.Paradigm.Dynamics.Dynamics TestState Unit where
  evolves := fun _ initialState finalState => initialState = finalState

def universalDynamics
    {State : Type uState} {Time : Type uTime} :
    PhysicsLogic.Paradigm.Dynamics.Dynamics State Time where
  evolves := fun _ _ _ => True

def initialSatisfactionWithoutPreservation :
    ConstraintConsistencyCompletionContext
      Unit TestState Unit TestConstraint where
  selectedSystem := ()
  selectedHamiltonianDynamics := initialToFinalDynamics
  selectedPrimaryConstraint := .primary
  selectedPrimaryConstraintFamily := primaryOnly
  selectedCompletedConstraintFamily := primaryOnly
  selectedHamiltonianDynamicsAt := fun _ _ => True
  selectedPrimaryConstraintFamilyAt := fun _ _ => True
  selectedCompletedConstraintFamilyAt := fun _ _ => True
  stateForSystem := fun _ _ => True
  constraintSatisfiedAt := fun _ state constraint =>
    state = .initial /\ constraint = .primary
  contradictoryConsistencyConditionAt := fun _ _ _ => False

theorem primary_setup_and_initial_satisfaction_do_not_imply_preservation :
    initialSatisfactionWithoutPreservation.PrimaryConstraintSetupAt
        initialSatisfactionWithoutPreservation.calculationModel /\
      initialSatisfactionWithoutPreservation.calculationModel.constraintSatisfiedAt
        () .initial .primary /\
      ¬(initialSatisfactionWithoutPreservation
        |>.CompletedConstraintFamilyPreservedAt
          initialSatisfactionWithoutPreservation.calculationModel) := by
  refine
    ⟨⟨rfl, ⟨⟨trivial, trivial, trivial⟩, rfl⟩⟩,
      ⟨rfl, rfl⟩, ?_⟩
  intro preserved
  have finalSatisfaction :=
    preserved .primary rfl () .initial .final trivial trivial
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
  cases finalSatisfaction.1

def preservedPrimaryWithoutCompletion :
    ConstraintConsistencyCompletionContext
      Unit TestState Unit TestConstraint where
  selectedSystem := ()
  selectedHamiltonianDynamics := identityDynamics
  selectedPrimaryConstraint := .primary
  selectedPrimaryConstraintFamily := primaryOnly
  selectedCompletedConstraintFamily := noConstraints
  selectedHamiltonianDynamicsAt := fun _ _ => True
  selectedPrimaryConstraintFamilyAt := fun _ _ => True
  selectedCompletedConstraintFamilyAt := fun _ _ => True
  stateForSystem := fun _ _ => True
  constraintSatisfiedAt := fun _ _ constraint => constraint = .primary
  contradictoryConsistencyConditionAt := fun _ _ _ => False

theorem preservation_of_primaries_does_not_include_them_in_a_completion :
    preservedPrimaryWithoutCompletion.PrimaryConstraintSetupAt
        preservedPrimaryWithoutCompletion.calculationModel /\
      preservedPrimaryWithoutCompletion.ConstraintPreservedAt
        preservedPrimaryWithoutCompletion.calculationModel .primary /\
      ¬(preservedPrimaryWithoutCompletion
        |>.PrimaryConstraintsIncludedAt
          preservedPrimaryWithoutCompletion.calculationModel) := by
  refine
    ⟨⟨rfl, ⟨⟨trivial, trivial, trivial⟩, rfl⟩⟩,
      ?_, ?_⟩
  · intro time initialPoint finalPoint initialState finalState evolution
      satisfied
    exact satisfied
  · intro included
    exact included .primary rfl

def inclusionWithoutPreservation :
    ConstraintConsistencyCompletionContext
      Unit TestState Unit TestConstraint where
  selectedSystem := ()
  selectedHamiltonianDynamics := initialToFinalDynamics
  selectedPrimaryConstraint := .primary
  selectedPrimaryConstraintFamily := primaryOnly
  selectedCompletedConstraintFamily := allConstraints
  selectedHamiltonianDynamicsAt := fun _ _ => True
  selectedPrimaryConstraintFamilyAt := fun _ _ => True
  selectedCompletedConstraintFamilyAt := fun _ _ => True
  stateForSystem := fun _ _ => True
  constraintSatisfiedAt := fun _ state constraint =>
    constraint = .primary ∨ state = .initial
  contradictoryConsistencyConditionAt := fun _ _ _ => False

theorem primary_inclusion_does_not_preserve_generated_constraints :
    inclusionWithoutPreservation.PrimaryConstraintsIncludedAt
        inclusionWithoutPreservation.calculationModel /\
      ¬(inclusionWithoutPreservation
        |>.CompletedConstraintFamilyPreservedAt
          inclusionWithoutPreservation.calculationModel) := by
  refine ⟨by intro constraint primary; trivial, ?_⟩
  intro preserved
  have finalSatisfaction :=
    preserved .generated trivial () .initial .final trivial trivial
      ⟨rfl, rfl⟩ (Or.inr rfl)
  rcases finalSatisfaction with generated | initial
  · cases generated
  · cases initial

def stableCompletedFamily :
    ConstraintConsistencyCompletionContext
      Unit TestState Unit TestConstraint where
  selectedSystem := ()
  selectedHamiltonianDynamics := universalDynamics
  selectedPrimaryConstraint := .primary
  selectedPrimaryConstraintFamily := primaryOnly
  selectedCompletedConstraintFamily := primaryOnly
  selectedHamiltonianDynamicsAt := fun _ _ => True
  selectedPrimaryConstraintFamilyAt := fun _ _ => True
  selectedCompletedConstraintFamilyAt := fun _ _ => True
  stateForSystem := fun _ _ => True
  constraintSatisfiedAt := fun _ _ constraint => constraint = .primary
  contradictoryConsistencyConditionAt := fun _ _ _ => False

theorem stableCompletedResult :
    stableCompletedFamily.EstablishedConstraintConsistencyAt
      stableCompletedFamily.calculationModel := by
  have setup :
      stableCompletedFamily.PrimaryConstraintSetupAt
        stableCompletedFamily.calculationModel :=
    ⟨rfl, ⟨⟨trivial, trivial, trivial⟩, rfl⟩⟩
  have included :
      stableCompletedFamily.PrimaryConstraintsIncludedAt
        stableCompletedFamily.calculationModel := by
    intro constraint primary
    exact primary
  have preserved :
      stableCompletedFamily.CompletedConstraintFamilyPreservedAt
        stableCompletedFamily.calculationModel := by
    intro constraint completed time initialPoint finalPoint initialState finalState
      evolution satisfied
    exact completed
  have calculation :
      stableCompletedFamily.ConsistencyCompletionCalculationAt
        stableCompletedFamily.calculationModel :=
    fun _ _ => ⟨included, preserved⟩
  exact
    stableCompletedFamily
      |>.applicable_route_establishes_constraint_consistency
        ⟨setup, id, calculation⟩

def completedConstraintWithoutGaugeBoundary :
    ConstraintGaugeBoundaryReadout Unit TestState Unit TestConstraint where
  system := ()
  selectedConstraint := .primary
  initialState := .initial
  finalState := .final
  preservationTime := ()
  firstGaugeRelatedState := .initial
  secondGaugeRelatedState := .final
  initialConstraintValue := 0
  finalConstraintValue := 0
  firstGaugeConstraintValue := 0
  secondGaugeConstraintValue := 0
  completedConstraintCount := 1
  preservationStepCount := 1
  constraintBracketResidual := 1
  independentGaugeGeneratorCount := 0
  gaugeOrbitDimension := 0
  physicalIdentificationResidual := 1

/--
A completed consistent constraint family does not classify its selected
primary member as gauge. The retained transition and constraint values match
the exact route, while the missing bracket closure, generator, orbit, and
physical-identification data are explicit.
-/
theorem consistent_completion_does_not_identify_constraints_as_gauge :
    stableCompletedFamily.EstablishedConstraintConsistencyAt
        stableCompletedFamily.calculationModel /\
      stableCompletedFamily.ConstraintConsistencyRouteApplicableAt
        stableCompletedFamily.calculationModel /\
        ConstraintConsistencyCalculationModel.MatchesConstraintConsistencyModelAt
            completedConstraintWithoutGaugeBoundary
              stableCompletedFamily.calculationModel /\
          completedConstraintWithoutGaugeBoundary.HasCompletedPreservedConstraintAt /\
            ¬completedConstraintWithoutGaugeBoundary.HasPhysicalGaugeIdentificationAt := by
  have route :=
    stableCompletedFamily.established_consistency_exposes_complete_route
      stableCompletedResult
  refine ⟨stableCompletedResult, route, ?_, ?_, ?_⟩
  · simp [ConstraintConsistencyCalculationModel.MatchesConstraintConsistencyModelAt,
      completedConstraintWithoutGaugeBoundary, stableCompletedFamily,
      calculationModel, modelAt, primaryOnly, universalDynamics]
  · norm_num [ConstraintGaugeBoundaryReadout.HasCompletedPreservedConstraintAt,
      completedConstraintWithoutGaugeBoundary]
  · norm_num [ConstraintGaugeBoundaryReadout.HasPhysicalGaugeIdentificationAt,
      ConstraintGaugeBoundaryReadout.HasConstraintSurfaceGaugeOrbitAt,
      ConstraintGaugeBoundaryReadout.HasFirstClassGeneratorClosureAt,
      completedConstraintWithoutGaugeBoundary]

def generatorClosureWithoutPreservationBoundary :
    ConstraintGaugeBoundaryReadout Unit TestState Unit TestConstraint where
  system := ()
  selectedConstraint := .primary
  initialState := .initial
  finalState := .final
  preservationTime := ()
  firstGaugeRelatedState := .initial
  secondGaugeRelatedState := .final
  initialConstraintValue := 0
  finalConstraintValue := 1
  firstGaugeConstraintValue := 0
  secondGaugeConstraintValue := 1
  completedConstraintCount := 1
  preservationStepCount := 1
  constraintBracketResidual := 0
  independentGaugeGeneratorCount := 1
  gaugeOrbitDimension := 0
  physicalIdentificationResidual := 1

/--
First-class or invariant-generator closure does not preserve a completed
constraint. The bracket residual vanishes and an independent generator is
present, but the model-matched transition leaves the selected surface.
-/
theorem generator_closure_does_not_preserve_a_completed_constraint :
    ConstraintConsistencyCalculationModel.MatchesConstraintConsistencyModelAt
        generatorClosureWithoutPreservationBoundary
          initialSatisfactionWithoutPreservation.calculationModel /\
      generatorClosureWithoutPreservationBoundary.HasFirstClassGeneratorClosureAt /\
        ¬generatorClosureWithoutPreservationBoundary.HasCompletedPreservedConstraintAt /\
          ¬(initialSatisfactionWithoutPreservation
            |>.CompletedConstraintFamilyPreservedAt
              initialSatisfactionWithoutPreservation.calculationModel) := by
  refine ⟨?_, ?_, ?_,
    primary_setup_and_initial_satisfaction_do_not_imply_preservation.2.2⟩
  · simp [ConstraintConsistencyCalculationModel.MatchesConstraintConsistencyModelAt,
      generatorClosureWithoutPreservationBoundary,
      initialSatisfactionWithoutPreservation, calculationModel,
      modelAt, primaryOnly, initialToFinalDynamics]
  · norm_num [ConstraintGaugeBoundaryReadout.HasFirstClassGeneratorClosureAt,
      generatorClosureWithoutPreservationBoundary]
  · norm_num [ConstraintGaugeBoundaryReadout.HasCompletedPreservedConstraintAt,
      generatorClosureWithoutPreservationBoundary]

def completedGaugeIdentificationBoundary :
    ConstraintGaugeBoundaryReadout Unit TestState Unit TestConstraint where
  system := ()
  selectedConstraint := .primary
  initialState := .initial
  finalState := .final
  preservationTime := ()
  firstGaugeRelatedState := .initial
  secondGaugeRelatedState := .final
  initialConstraintValue := 0
  finalConstraintValue := 0
  firstGaugeConstraintValue := 0
  secondGaugeConstraintValue := 0
  completedConstraintCount := 1
  preservationStepCount := 1
  constraintBracketResidual := 0
  independentGaugeGeneratorCount := 1
  gaugeOrbitDimension := 1
  physicalIdentificationResidual := 0

/--
Consistency and gauge interpretation are compatible when preservation,
first-class closure, a nontrivial constraint-surface orbit, and the physical
identification bridge are all supplied.
-/
theorem completed_constraint_can_support_physical_gauge_identification :
    stableCompletedFamily.EstablishedConstraintConsistencyAt
        stableCompletedFamily.calculationModel /\
      ConstraintConsistencyCalculationModel.MatchesConstraintConsistencyModelAt
          completedGaugeIdentificationBoundary
            stableCompletedFamily.calculationModel /\
        completedGaugeIdentificationBoundary.HasCompletedPreservedConstraintAt /\
          completedGaugeIdentificationBoundary.HasPhysicalGaugeIdentificationAt := by
  refine ⟨stableCompletedResult, ?_, ?_, ?_⟩
  · simp [ConstraintConsistencyCalculationModel.MatchesConstraintConsistencyModelAt,
      completedGaugeIdentificationBoundary, stableCompletedFamily,
      calculationModel, modelAt, primaryOnly, universalDynamics]
  · norm_num [ConstraintGaugeBoundaryReadout.HasCompletedPreservedConstraintAt,
      completedGaugeIdentificationBoundary]
  · norm_num [ConstraintGaugeBoundaryReadout.HasPhysicalGaugeIdentificationAt,
      ConstraintGaugeBoundaryReadout.HasConstraintSurfaceGaugeOrbitAt,
      ConstraintGaugeBoundaryReadout.HasFirstClassGeneratorClosureAt,
      completedGaugeIdentificationBoundary]
    decide

/--
Even the complete output-led consistency result and ordinary explanation do
not reconstruct a missing paper-local derivation.
-/
theorem
    complete_constraint_consistency_outputs_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    stableCompletedFamily.EstablishedConstraintConsistencyAt
        stableCompletedFamily.calculationModel /\
      (stableCompletedFamily
        |>.DirectStructuralConstraintConsistencyCompletionExplanationAt
          stableCompletedFamily.calculationModel) /\
        ¬(stableCompletedFamily
          |>.DirectSourceStructuralConstraintConsistencyCompletionExplanationAt
            stableCompletedFamily.calculationModel ()
              (fun _ : Unit => False)) := by
  have established := stableCompletedResult
  have route :
      stableCompletedFamily.ConstraintConsistencyRouteApplicableAt
        stableCompletedFamily.calculationModel :=
    stableCompletedFamily
      |>.established_consistency_exposes_complete_route established
  have ordinary :=
    stableCompletedFamily
      |>.applicable_route_realizes_structural_constraint_consistency_completion
        stableCompletedFamily.calculationModel route
  refine ⟨established, ordinary, ?_⟩
  intro sourceExplanation
  exact
    stableCompletedFamily
      |>.source_structural_constraint_consistency_completion_explanation_exposes_derivation
        stableCompletedFamily.calculationModel sourceExplanation

def vacuousCalculationWithoutPrimarySetup :
    ConstraintConsistencyCompletionContext
      Unit Unit Unit TestConstraint where
  selectedSystem := ()
  selectedHamiltonianDynamics := universalDynamics
  selectedPrimaryConstraint := .primary
  selectedPrimaryConstraintFamily := noConstraints
  selectedCompletedConstraintFamily := noConstraints
  selectedHamiltonianDynamicsAt := fun _ _ => True
  selectedPrimaryConstraintFamilyAt := fun _ _ => True
  selectedCompletedConstraintFamilyAt := fun _ _ => True
  stateForSystem := fun _ _ => True
  constraintSatisfiedAt := fun _ _ _ => False
  contradictoryConsistencyConditionAt := fun _ _ _ => False

theorem implication_valued_calculation_without_setup_is_not_applicable :
    vacuousCalculationWithoutPrimarySetup.ConsistencyCompletionCalculationAt
        vacuousCalculationWithoutPrimarySetup.calculationModel /\
      ¬(vacuousCalculationWithoutPrimarySetup.PrimaryConstraintSetupAt
        vacuousCalculationWithoutPrimarySetup.calculationModel) /\
      ¬(vacuousCalculationWithoutPrimarySetup
        |>.ConstraintConsistencyRouteApplicableAt
          vacuousCalculationWithoutPrimarySetup.calculationModel) /\
      ¬(vacuousCalculationWithoutPrimarySetup
        |>.EstablishedConstraintConsistencyAt
          vacuousCalculationWithoutPrimarySetup.calculationModel) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.2
  · intro setup
    exact setup.2.2
  · intro applicable
    exact applicable.1.2.2
  · intro established
    exact established.2.2.2.2.1

theorem implication_valued_calculation_without_setup_is_not_directly_nonvacuous :
    vacuousCalculationWithoutPrimarySetup.ConsistencyCompletionCalculationAt
        vacuousCalculationWithoutPrimarySetup.calculationModel ∧
      ¬(vacuousCalculationWithoutPrimarySetup.calculationModel
        |>.NonvacuousConstraintConsistencyCompletionAt) := by
  constructor
  · exact
      implication_valued_calculation_without_setup_is_not_applicable.1
  · intro direct
    exact direct.2.2.2.1

theorem empty_family_laws_do_not_supply_a_selected_primary_constraint :
    vacuousCalculationWithoutPrimarySetup.PrimaryConstraintsIncludedAt
        vacuousCalculationWithoutPrimarySetup.calculationModel /\
      vacuousCalculationWithoutPrimarySetup.CompletedConstraintFamilyPreservedAt
          vacuousCalculationWithoutPrimarySetup.calculationModel /\
        ¬(vacuousCalculationWithoutPrimarySetup.SelectedPrimaryConstraintAt
          vacuousCalculationWithoutPrimarySetup.calculationModel) := by
  refine ⟨?_, ?_, ?_⟩
  · intro constraint primary
    exact False.elim primary
  · intro constraint completed
    exact False.elim completed
  · intro selected
    exact selected.2

def selectedDynamics :
    PhysicsLogic.Paradigm.Dynamics.Dynamics Bool Unit :=
  universalDynamics

def rejectedDynamics :
    PhysicsLogic.Paradigm.Dynamics.Dynamics Bool Unit where
  evolves := fun _ _ _ => False

def falseOnly (constraint : Bool) : Prop := constraint = false

def selectedDataSensitive :
    ConstraintConsistencyCompletionContext Bool Bool Unit Bool where
  selectedSystem := false
  selectedHamiltonianDynamics := selectedDynamics
  selectedPrimaryConstraint := false
  selectedPrimaryConstraintFamily := falseOnly
  selectedCompletedConstraintFamily := fun _ => True
  selectedHamiltonianDynamicsAt := fun _ _ => True
  selectedPrimaryConstraintFamilyAt := fun _ _ => True
  selectedCompletedConstraintFamilyAt := fun _ _ => True
  stateForSystem := fun _ _ => True
  constraintSatisfiedAt := fun _ _ _ => True
  contradictoryConsistencyConditionAt := fun _ _ _ => False

def selectedDataModel := selectedDataSensitive.calculationModel

def rejectedDynamicsModel :=
  { selectedDataModel with hamiltonianDynamics := rejectedDynamics }

def rejectedPrimaryFamilyModel :=
  { selectedDataModel with primaryConstraintFamily := fun _ => False }

def rejectedCompletedFamilyModel :=
  { selectedDataModel with completedConstraintFamily := fun _ => False }

def changedPrimaryConstraintModel :=
  { selectedDataModel with primaryConstraint := true }

theorem selected_dynamics_and_constraint_families_are_not_semantically_inert :
    selectedDataSensitive.SelectedConstraintConsistencySemanticsAt
        selectedDataModel /\
      ¬(selectedDataSensitive.SelectedConstraintConsistencySemanticsAt
        rejectedDynamicsModel) /\
      ¬(selectedDataSensitive.SelectedConstraintConsistencySemanticsAt
        rejectedPrimaryFamilyModel) /\
      ¬(selectedDataSensitive.SelectedConstraintConsistencySemanticsAt
        rejectedCompletedFamilyModel) /\
      ¬(selectedDataSensitive.SelectedConstraintConsistencySemanticsAt
        changedPrimaryConstraintModel) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg
      (fun model => model.hamiltonianDynamics.evolves () false false) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model => model.primaryConstraintFamily false) selected
    simp [rejectedPrimaryFamilyModel, selectedDataModel,
      selectedDataSensitive, falseOnly, calculationModel, modelAt] at changed
  · intro selected
    have changed := congrArg
      (fun model => model.completedConstraintFamily false) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg ConstraintConsistencyCalculationModel.primaryConstraint
      selected
    cases changed

def changedSystemModel :=
  { selectedDataModel with system := true }

def changedHamiltonianSelectionModel :=
  { selectedDataModel with selectedHamiltonianDynamicsAt := fun _ _ => False }

def changedPrimarySelectionModel :=
  { selectedDataModel with
      selectedPrimaryConstraintFamilyAt := fun _ _ => False }

def changedCompletedSelectionModel :=
  { selectedDataModel with
      selectedCompletedConstraintFamilyAt := fun _ _ => False }

def changedStateMembershipModel :=
  { selectedDataModel with stateForSystem := fun _ _ => False }

def changedConstraintSatisfactionModel :=
  { selectedDataModel with constraintSatisfiedAt := fun _ _ _ => False }

def changedContradictionRelationModel :=
  { selectedDataModel with
      contradictoryConsistencyConditionAt := fun _ _ _ => True }

theorem selected_constraint_consistency_indices_and_relations_are_not_semantically_inert :
    selectedDataSensitive.SelectedConstraintConsistencySemanticsAt
        selectedDataModel /\
      ¬(selectedDataSensitive.SelectedConstraintConsistencySemanticsAt
        changedSystemModel) /\
      ¬(selectedDataSensitive.SelectedConstraintConsistencySemanticsAt
        rejectedDynamicsModel) /\
      ¬(selectedDataSensitive.SelectedConstraintConsistencySemanticsAt
        rejectedPrimaryFamilyModel) /\
      ¬(selectedDataSensitive.SelectedConstraintConsistencySemanticsAt
        rejectedCompletedFamilyModel) /\
      ¬(selectedDataSensitive.SelectedConstraintConsistencySemanticsAt
        changedPrimaryConstraintModel) /\
      ¬(selectedDataSensitive.SelectedConstraintConsistencySemanticsAt
        changedHamiltonianSelectionModel) /\
      ¬(selectedDataSensitive.SelectedConstraintConsistencySemanticsAt
        changedPrimarySelectionModel) /\
      ¬(selectedDataSensitive.SelectedConstraintConsistencySemanticsAt
        changedCompletedSelectionModel) /\
      ¬(selectedDataSensitive.SelectedConstraintConsistencySemanticsAt
        changedStateMembershipModel) /\
      ¬(selectedDataSensitive.SelectedConstraintConsistencySemanticsAt
        changedConstraintSatisfactionModel) /\
      ¬(selectedDataSensitive.SelectedConstraintConsistencySemanticsAt
        changedContradictionRelationModel) := by
  refine ⟨rfl, ?_,
    selected_dynamics_and_constraint_families_are_not_semantically_inert.2.1,
    selected_dynamics_and_constraint_families_are_not_semantically_inert.2.2.1,
    selected_dynamics_and_constraint_families_are_not_semantically_inert.2.2.2.1,
    selected_dynamics_and_constraint_families_are_not_semantically_inert.2.2.2.2,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg ConstraintConsistencyCalculationModel.system
      selected
    cases changed
  · intro selected
    have changed := congrArg
      (fun model => model.selectedHamiltonianDynamicsAt false selectedDynamics)
        selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model => model.selectedPrimaryConstraintFamilyAt false falseOnly)
        selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model =>
        model.selectedCompletedConstraintFamilyAt false (fun _ => True))
          selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model => model.stateForSystem false false) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model => model.constraintSatisfiedAt false false false) selected
    change False = True at changed
    exact Eq.mpr changed trivial
  · intro selected
    have changed := congrArg
      (fun model => model.contradictoryConsistencyConditionAt
        false selectedDynamics falseOnly) selected
    change True = False at changed
    exact Eq.mp changed trivial

inductive DirectConsistencyState where
  | initial
  | final
  | outside
deriving DecidableEq, Repr

def directConsistencyDynamics :
    PhysicsLogic.Paradigm.Dynamics.Dynamics DirectConsistencyState Unit where
  evolves := fun _ initialState finalState =>
    initialState = .initial ∧
      (finalState = .final ∨ finalState = .outside)

def directRejectedDynamics :
    PhysicsLogic.Paradigm.Dynamics.Dynamics DirectConsistencyState Unit where
  evolves := fun _ _ _ => False

def directConstraintConsistencyContext :
    ConstraintConsistencyCompletionContext
      Bool DirectConsistencyState Unit Bool where
  selectedSystem := false
  selectedHamiltonianDynamics := directConsistencyDynamics
  selectedPrimaryConstraint := false
  selectedPrimaryConstraintFamily := falseOnly
  selectedCompletedConstraintFamily := fun _ => True
  selectedHamiltonianDynamicsAt := fun system dynamics =>
    system = false ∧ dynamics.evolves () .initial .final
  selectedPrimaryConstraintFamilyAt := fun system family =>
    system = false ∧ family false ∧ ¬family true
  selectedCompletedConstraintFamilyAt := fun system family =>
    system = false ∧ family false ∧ family true
  stateForSystem := fun system state =>
    system = false ∧ state ≠ .outside
  constraintSatisfiedAt := fun system state _ =>
    system = false ∧ state ≠ .outside
  contradictoryConsistencyConditionAt := fun system dynamics family =>
    system = true ∨
      ¬dynamics.evolves () .initial .final ∨
        ¬family false

def directConstraintConsistencyModel :
    ConstraintConsistencyCalculationModel
      Bool DirectConsistencyState Unit Bool :=
  directConstraintConsistencyContext.calculationModel

inductive DirectConstraintConsistencyIndex where
  | system
  | hamiltonianDynamics
  | primaryConstraint
  | primaryConstraintFamily
  | completedConstraintFamily
deriving DecidableEq, Repr

inductive DirectConstraintConsistencyRelation where
  | hamiltonianSelection
  | primaryFamilySelection
  | completedFamilySelection
  | stateMembership
  | constraintSatisfaction
  | contradictoryCondition
deriving DecidableEq, Repr

def modelWithChangedDirectConstraintConsistencyIndex
    (index : DirectConstraintConsistencyIndex) :
    ConstraintConsistencyCalculationModel
      Bool DirectConsistencyState Unit Bool :=
  match index with
  | .system => { directConstraintConsistencyModel with system := true }
  | .hamiltonianDynamics =>
      {
        directConstraintConsistencyModel with
        hamiltonianDynamics := directRejectedDynamics
      }
  | .primaryConstraint =>
      { directConstraintConsistencyModel with primaryConstraint := true }
  | .primaryConstraintFamily =>
      {
        directConstraintConsistencyModel with
        primaryConstraintFamily := fun _ => False
      }
  | .completedConstraintFamily =>
      {
        directConstraintConsistencyModel with
        completedConstraintFamily := fun _ => False
      }

def modelWithChangedDirectConstraintConsistencyRelation
    (relation : DirectConstraintConsistencyRelation) :
    ConstraintConsistencyCalculationModel
      Bool DirectConsistencyState Unit Bool :=
  match relation with
  | .hamiltonianSelection =>
      {
        directConstraintConsistencyModel with
        selectedHamiltonianDynamicsAt := fun _ _ => False
      }
  | .primaryFamilySelection =>
      {
        directConstraintConsistencyModel with
        selectedPrimaryConstraintFamilyAt := fun _ _ => False
      }
  | .completedFamilySelection =>
      {
        directConstraintConsistencyModel with
        selectedCompletedConstraintFamilyAt := fun _ _ => False
      }
  | .stateMembership =>
      {
        directConstraintConsistencyModel with
        stateForSystem := fun _ _ => True
      }
  | .constraintSatisfaction =>
      {
        directConstraintConsistencyModel with
        constraintSatisfiedAt := fun system state _ =>
          system = false ∧ state = .initial
      }
  | .contradictoryCondition =>
      {
        directConstraintConsistencyModel with
        contradictoryConsistencyConditionAt := fun _ _ _ => True
      }

theorem direct_model_exhibits_nonvacuous_constraint_consistency_completion :
    directConstraintConsistencyModel
      |>.NonvacuousConstraintConsistencyCompletionAt := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [directConstraintConsistencyModel, directConstraintConsistencyContext,
      calculationModel, modelAt, directConsistencyDynamics]
  · simp [directConstraintConsistencyModel, directConstraintConsistencyContext,
      calculationModel, modelAt, falseOnly]
  · simp [directConstraintConsistencyModel, directConstraintConsistencyContext,
      calculationModel, modelAt]
  · simp [directConstraintConsistencyModel, directConstraintConsistencyContext,
      calculationModel, modelAt, falseOnly]
  · simp [directConstraintConsistencyModel, directConstraintConsistencyContext,
      calculationModel, modelAt, directConsistencyDynamics, falseOnly]
  · intro constraint _primary
    trivial
  · intro constraint _completed time initialPoint finalPoint initialInSystem
      finalInSystem evolution _initialSatisfied
    change (false = false ∧ initialPoint ≠ .outside) at initialInSystem
    change (false = false ∧ finalPoint ≠ .outside) at finalInSystem
    change
      (initialPoint = .initial ∧
        (finalPoint = .final ∨ finalPoint = .outside)) at evolution
    change (false = false ∧ finalPoint ≠ .outside)
    rcases initialInSystem with ⟨_, _initialNotOutside⟩
    rcases finalInSystem with ⟨_, finalNotOutside⟩
    rcases evolution with ⟨rfl, rfl | rfl⟩
    · exact ⟨rfl, by simp⟩
    · exact False.elim (finalNotOutside rfl)

theorem every_selected_constraint_consistency_index_directly_changes_nonvacuous_completion :
    ∀ index : DirectConstraintConsistencyIndex,
      (directConstraintConsistencyModel
        |>.NonvacuousConstraintConsistencyCompletionAt) ∧
        ¬(modelWithChangedDirectConstraintConsistencyIndex index
          |>.NonvacuousConstraintConsistencyCompletionAt) := by
  intro index
  constructor
  · exact direct_model_exhibits_nonvacuous_constraint_consistency_completion
  · cases index <;>
      simp [ConstraintConsistencyCalculationModel.NonvacuousConstraintConsistencyCompletionAt,
        modelWithChangedDirectConstraintConsistencyIndex,
        directConstraintConsistencyModel, directConstraintConsistencyContext,
        calculationModel, modelAt, directConsistencyDynamics,
        directRejectedDynamics, falseOnly]

theorem every_constraint_consistency_relation_directly_changes_nonvacuous_completion :
    ∀ relation : DirectConstraintConsistencyRelation,
      (directConstraintConsistencyModel
        |>.NonvacuousConstraintConsistencyCompletionAt) ∧
        ¬(modelWithChangedDirectConstraintConsistencyRelation relation
          |>.NonvacuousConstraintConsistencyCompletionAt) := by
  intro relation
  constructor
  · exact direct_model_exhibits_nonvacuous_constraint_consistency_completion
  · cases relation with
    | hamiltonianSelection =>
        simp [ConstraintConsistencyCalculationModel.NonvacuousConstraintConsistencyCompletionAt,
          modelWithChangedDirectConstraintConsistencyRelation,
          directConstraintConsistencyModel, directConstraintConsistencyContext,
          calculationModel, modelAt, directConsistencyDynamics, falseOnly]
    | primaryFamilySelection =>
        simp [ConstraintConsistencyCalculationModel.NonvacuousConstraintConsistencyCompletionAt,
          modelWithChangedDirectConstraintConsistencyRelation,
          directConstraintConsistencyModel, directConstraintConsistencyContext,
          calculationModel, modelAt, directConsistencyDynamics, falseOnly]
    | completedFamilySelection =>
        simp [ConstraintConsistencyCalculationModel.NonvacuousConstraintConsistencyCompletionAt,
          modelWithChangedDirectConstraintConsistencyRelation,
          directConstraintConsistencyModel, directConstraintConsistencyContext,
          calculationModel, modelAt, directConsistencyDynamics, falseOnly]
    | stateMembership =>
        intro direct
        rcases direct with ⟨_, _, _, _, _, _, preserved⟩
        have finalSatisfied :=
          preserved false trivial () .initial .outside trivial trivial
            ⟨rfl, Or.inr rfl⟩ ⟨rfl, by decide⟩
        exact finalSatisfied.2 rfl
    | constraintSatisfaction =>
        intro direct
        rcases direct with ⟨_, _, _, _, _, _, preserved⟩
        have finalSatisfied :=
          preserved false trivial () .initial .final
            ⟨rfl, by decide⟩
            ⟨rfl, by decide⟩
            ⟨rfl, Or.inl rfl⟩
            ⟨rfl, rfl⟩
        cases finalSatisfied.2
    | contradictoryCondition =>
        simp [ConstraintConsistencyCalculationModel.NonvacuousConstraintConsistencyCompletionAt,
          modelWithChangedDirectConstraintConsistencyRelation,
          directConstraintConsistencyModel, directConstraintConsistencyContext,
          calculationModel, modelAt, directConsistencyDynamics, falseOnly]

theorem all_eleven_constraint_consistency_model_components_directly_change_nonvacuous_completion :
    (directConstraintConsistencyModel
      |>.NonvacuousConstraintConsistencyCompletionAt) ∧
      (∀ index : DirectConstraintConsistencyIndex,
        ¬(modelWithChangedDirectConstraintConsistencyIndex index
          |>.NonvacuousConstraintConsistencyCompletionAt)) ∧
        ∀ relation : DirectConstraintConsistencyRelation,
          ¬(modelWithChangedDirectConstraintConsistencyRelation relation
            |>.NonvacuousConstraintConsistencyCompletionAt) := by
  constructor
  · exact direct_model_exhibits_nonvacuous_constraint_consistency_completion
  constructor
  · intro index
    exact
      (every_selected_constraint_consistency_index_directly_changes_nonvacuous_completion
        index).2
  · intro relation
    exact
      (every_constraint_consistency_relation_directly_changes_nonvacuous_completion
        relation).2

inductive TestTheory where
  | selected
deriving DecidableEq, Repr

inductive TestWorld where
  | selected
deriving DecidableEq, Repr

def rejectingInterpretation :
    ConstraintConsistencyInterpretation
      TestTheory TestWorld Unit TestState Unit TestConstraint where
  theoryUsesConstraintModel := fun _ _ => False
  constraintModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem completed_technical_consistency_does_not_supply_theory_model_grounding :
    stableCompletedFamily.EstablishedConstraintConsistencyAt
        stableCompletedFamily.calculationModel /\
      ¬(stableCompletedFamily.TheoryModelGroundingAt
        rejectingInterpretation .selected .selected
          stableCompletedFamily.calculationModel) := by
  constructor
  · exact stableCompletedResult
  · intro grounding
    exact grounding.1.1.2.2

def allUnitConsistencyClaimsDeclaredTrue :
    ConstraintConsistencyInterpretation
      TestTheory TestWorld Unit Unit Unit TestConstraint where
  theoryUsesConstraintModel := fun _ _ => True
  constraintModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

/-- Exact model selection without an actual primary member cannot ground. -/
theorem absent_primary_constraint_setup_cannot_supply_theory_model_grounding :
    ¬(vacuousCalculationWithoutPrimarySetup.TheoryModelGroundingAt
      allUnitConsistencyClaimsDeclaredTrue .selected .selected
        vacuousCalculationWithoutPrimarySetup.calculationModel) := by
  intro grounding
  have setup :=
    vacuousCalculationWithoutPrimarySetup
      |>.theory_model_grounding_exposes_selected_setup grounding
  exact setup.1.2.2

def allConsistencyClaimsDeclaredTrue :
    ConstraintConsistencyInterpretation
      TestTheory TestWorld Unit TestState Unit TestConstraint where
  theoryUsesConstraintModel := fun _ _ => True
  constraintModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem theory_model_grounding_does_not_supply_completion_route :
    inclusionWithoutPreservation.TheoryModelGroundingAt
        allConsistencyClaimsDeclaredTrue .selected .selected
          inclusionWithoutPreservation.calculationModel /\
      ¬(inclusionWithoutPreservation
        |>.ConstraintConsistencyRouteApplicableAt
          inclusionWithoutPreservation.calculationModel) := by
  constructor
  · apply
      inclusionWithoutPreservation
        |>.theory_model_inputs_establish_grounding
          allConsistencyClaimsDeclaredTrue
    · exact
        ⟨⟨rfl, ⟨⟨trivial, trivial, trivial⟩, rfl⟩⟩, id⟩
    · trivial
    · trivial
    · intro _ _
      trivial
    · intro _ _
      trivial
  · intro route
    have outputs := route.2.2 route.1.2 route.2.1
    exact primary_inclusion_does_not_preserve_generated_constraints.2 outputs.2

theorem theory_and_world_consistency_do_not_reconstruct_completion_route :
    let semantic :=
      inclusionWithoutPreservation.toTheoryModelContext
        allConsistencyClaimsDeclaredTrue
    let theory :=
      constraintConsistencyTheoryAt TestTheory.selected
        inclusionWithoutPreservation.calculationModel
    let world :=
      constraintConsistencyWorldAt TestWorld.selected
        inclusionWithoutPreservation.calculationModel
    (forall claim, semantic.theoryEntails theory claim ()) /\
      (forall claim, semantic.trueIn world claim ()) /\
        ¬(inclusionWithoutPreservation
          |>.ConstraintConsistencyRouteApplicableAt
            inclusionWithoutPreservation.calculationModel) := by
  dsimp
  constructor
  · intro _
    exact ⟨trivial, trivial⟩
  · constructor
    · intro _
      exact ⟨trivial, trivial⟩
    · intro route
      have outputs := route.2.2 route.1.2 route.2.1
      exact primary_inclusion_does_not_preserve_generated_constraints.2 outputs.2

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalConstraintSource where
  | dirac1950GeneralizedHamiltonianDynamics
  | andersonBergmann1951CovariantFieldConstraints
deriving DecidableEq, Repr

inductive PhysicalConstraintApplication where
  | diracSingularHamiltonianCompletion
  | diracSecondClassModifiedBracket
  | diracSupplementaryConditionReduction
  | diracInstantRelativisticForm
  | diracPointRelativisticForm
  | diracFrontRelativisticForm
  | diracGeneralSpacelikeSurface
  | diracConditionalQuantization
  | andersonBergmannElectromagneticGenerator
  | andersonBergmannCoordinateGenerator
  | andersonBergmannQualifiedInitialValue
deriving DecidableEq, Repr

inductive PhysicalConstraintDerivation where
  | singularLegendreWeakStrongHamiltonianAndIteratedConsistency
  | invertibleSecondClassMatrixAndModifiedPoissonBracket
  | supplementaryRestrictionOfArbitraryFirstClassMotion
  | firstClassRelativisticDeformationCounting
  | firstClassStateConditionsAndUnresolvedOperatorOrdering
  | electromagneticBianchiPrimarySecondaryDescriptorGenerator
  | coordinateBianchiVelocityDependentEightConstraintGenerator
  | globallyChosenHamiltonianPreservedInitialDataAndSingularScope
deriving DecidableEq, Repr

inductive PhysicalConstraintRelativisticForm where
  | notSelected
  | instant
  | point
  | front
  | generalSpacelikeSurface
deriving DecidableEq, Repr

inductive PhysicalConstraintInterpretiveClaim where
  | selectedSourceConstraintCompletionIsEstablished
  | weakConstraintCanBeInsertedStronglyIntoPoissonBrackets
  | primaryConstraintsAutomaticallyRemainPreserved
  | firstClassMultiplierCanBeFixedWithoutSupplementaryConditions
  | secondClassMultiplierRemainsArbitrary
  | singularSecondClassMatrixAdmitsDiracReduction
  | firstClassGaugeOrbitsAutomaticallyIdentifyPhysicalStates
  | equalRelativisticFreedomCountIdentifiesInstantAndPointForms
  | descriptorOrderUpperBoundFixesExactConstraintCount
  | electromagneticGaugeGeneratorNeedsNoDescriptorDerivative
  | coordinateGaugeGeneratorIsVelocityIndependentOffSurface
  | generatorFunctionGroupByItselfPreservesConstraints
  | fixedHamiltonianInitialUniquenessForbidsChangedHamiltonians
  | classicalConstraintCompletionSolvesOperatorOrdering
  | singularRegionCovariantQuantizationHasAlreadyBeenCompleted
deriving DecidableEq, Repr

structure PhysicalConstraintConsistencyReadout where
  source : PhysicalConstraintSource
  application : PhysicalConstraintApplication
  derivation : PhysicalConstraintDerivation
  relativisticForm : PhysicalConstraintRelativisticForm
  coordinateCount : Nat
  phaseSpaceDimension : Nat
  primaryConstraintCount : Nat
  secondaryConstraintCount : Nat
  completedConstraintCount : Nat
  firstClassPrimaryCount : Nat
  firstClassConstraintCount : Nat
  secondClassConstraintCount : Nat
  arbitraryMultiplierCount : Nat
  determinedMultiplierCount : Nat
  gaugeOrbitDimension : Nat
  reducedPhysicalPhaseDimension : Nat
  descriptorCount : Nat
  descriptorTimeDerivativeOrder : Nat
  descriptorConstraintUpperBound : Nat
  relativisticRequiredFreedomCount : Nat
  preservationStepCount : Nat
  consistencyTypeOneCount : Nat
  consistencyTypeTwoCount : Nat
  consistencyTypeThreeCount : Nat
  consistencyTypeFourCount : Nat
  electromagneticBracketClosureCount : Nat
  coordinateBracketClosureCount : Nat
  initialSatisfiedConstraintCount : Nat
  preservedConstraintCount : Nat
  chosenHamiltonianRegionCount : Nat
  canonicalSolutionCount : Nat
  weakCanonicalHamiltonianValue : ℚ
  weakTotalHamiltonianValue : ℚ
  shellCanonicalHamiltonianValue : ℚ
  shellTotalHamiltonianValue : ℚ
  primaryConstraintValueOnSurface : ℚ
  primaryConstraintValueOffSurface : ℚ
  arbitraryMultiplierValue : ℚ
  determinedMultiplierValue : ℚ
  weakConstraintPoissonBracketValue : ℚ
  firstClassBracketResidual : ℚ
  secondClassMatrixZeroOne : ℚ
  secondClassMatrixOneZero : ℚ
  secondClassMatrixDeterminant : ℚ
  inverseSecondClassMatrixZeroOne : ℚ
  inverseSecondClassMatrixOneZero : ℚ
  observableOriginalPoissonBracket : ℚ
  observableFirstConstraintBracket : ℚ
  observableSecondConstraintBracket : ℚ
  firstConstraintTargetBracket : ℚ
  secondConstraintTargetBracket : ℚ
  modifiedBracketCorrection : ℚ
  modifiedObservableBracket : ℚ
  reducedSecondClassConstraintBracket : ℚ
  electromagneticDescriptorValue : ℚ
  electromagneticDescriptorDerivativeValue : ℚ
  electromagneticPrimaryMomentumOffSurface : ℚ
  electromagneticPrimaryMomentumOnSurface : ℚ
  electromagneticSpatialDivergenceOffSurface : ℚ
  electromagneticSpatialDivergenceOnSurface : ℚ
  electromagneticGeneratorOffSurface : ℚ
  electromagneticGeneratorOnPrimarySurface : ℚ
  electromagneticGeneratorOnCompletedSurface : ℚ
  electromagneticPrimarySecondaryBracket : ℚ
  electromagneticPrimaryHamiltonianBracket : ℚ
  electromagneticSecondaryHamiltonianBracket : ℚ
  coordinateDescriptorValue : ℚ
  coordinateDescriptorDerivativeValue : ℚ
  coordinatePrimaryValueOffSurface : ℚ
  coordinatePrimaryValueOnSurface : ℚ
  coordinateVelocityValue : ℚ
  coordinateVelocityFreeCoefficient : ℚ
  coordinateVelocityContributionOffSurface : ℚ
  coordinateVelocityContributionOnPrimarySurface : ℚ
  coordinateGeneratorBraceOffSurface : ℚ
  coordinateGeneratorBraceOnPrimarySurface : ℚ
  coordinateGeneratorOffSurface : ℚ
  coordinateGeneratorOnPrimarySurface : ℚ
  coordinatePrimaryHamiltonianBracketOffSurface : ℚ
  coordinateSecondaryConstraintOffSurface : ℚ
  coordinatePrimaryPrimaryBracketOnSurface : ℚ
  coordinateSecondarySecondaryBracketOnSurface : ℚ
  coordinateSecondaryPrimaryBracketOnSurface : ℚ
  sourceSpecificDerivationObtains : Bool
  singularLegendreMapEstablished : Bool
  primaryConstraintFamilySelected : Bool
  canonicalHamiltonianConstructed : Bool
  weakAndStrongHamiltonianScopesDistinct : Bool
  weakPoissonSubstitutionPermitted : Bool
  allPrimaryConstraintsIncluded : Bool
  generatedSecondaryConstraintsIncluded : Bool
  allCompletedConstraintsPreserved : Bool
  contradictionExcluded : Bool
  firstClassBracketsCloseWeakly : Bool
  secondClassBracketMatrixInvertible : Bool
  secondClassFamilyEven : Bool
  firstClassPrimaryMultipliersArbitrary : Bool
  secondClassMultipliersDetermined : Bool
  modifiedBracketObeysPoissonLaws : Bool
  secondClassConstraintsStrongAfterReduction : Bool
  modifiedBracketPreservesHamiltonEquations : Bool
  firstClassMotionsIntegrable : Bool
  supplementaryConditionsImposed : Bool
  arbitraryMotionReducedBySupplementaryConditions : Bool
  supplementaryConditionsPreserveIntegrability : Bool
  physicalGaugeIdentificationEstablished : Bool
  infiniteRelativisticFreedomFamily : Bool
  invariantVariationalIdentityEstablished : Bool
  generalizedBianchiIdentityEstablished : Bool
  invariantGeneratorFunctionGroupEstablished : Bool
  generatorHamiltonianBracketClosureEstablished : Bool
  generatorAmbiguousByQuadraticPrimaryTerms : Bool
  electromagneticGeneratorRequiresDescriptorDerivative : Bool
  coordinateGeneratorRequiresVelocityTerms : Bool
  coordinateVelocityContributionVanishesOnPrimarySurface : Bool
  fixedHamiltonianChosenGlobally : Bool
  coordinateChangeAwayFromInitialSurfaceChangesHamiltonian : Bool
  uniqueCanonicalSolutionForChosenHamiltonian : Bool
  operatorOrderingResolved : Bool
  firstClassQuantumStateConditionsAvailable : Bool
  secondClassRemovedBeforeQuantization : Bool
  multiplierOperatorsIntroduced : Bool
  quantumConstraintAlgebraConsistencyProved : Bool
  singularRegionFormulationAvailable : Bool
  covariantQuantizationReady : Bool

def physicalDirac1950IteratedConsistencyReadout :
    PhysicalConstraintConsistencyReadout where
  source := .dirac1950GeneralizedHamiltonianDynamics
  application := .diracSingularHamiltonianCompletion
  derivation := .singularLegendreWeakStrongHamiltonianAndIteratedConsistency
  relativisticForm := .notSelected
  coordinateCount := 4
  phaseSpaceDimension := 8
  primaryConstraintCount := 3
  secondaryConstraintCount := 1
  completedConstraintCount := 4
  firstClassPrimaryCount := 1
  firstClassConstraintCount := 2
  secondClassConstraintCount := 2
  arbitraryMultiplierCount := 1
  determinedMultiplierCount := 2
  gaugeOrbitDimension := 2
  reducedPhysicalPhaseDimension := 2
  descriptorCount := 1
  descriptorTimeDerivativeOrder := 1
  descriptorConstraintUpperBound := 2
  relativisticRequiredFreedomCount := 0
  preservationStepCount := 1
  consistencyTypeOneCount := 2
  consistencyTypeTwoCount := 1
  consistencyTypeThreeCount := 1
  consistencyTypeFourCount := 0
  electromagneticBracketClosureCount := 3
  coordinateBracketClosureCount := 3
  initialSatisfiedConstraintCount := 4
  preservedConstraintCount := 4
  chosenHamiltonianRegionCount := 1
  canonicalSolutionCount := 1
  weakCanonicalHamiltonianValue := 7
  weakTotalHamiltonianValue := 7
  shellCanonicalHamiltonianValue := 7
  shellTotalHamiltonianValue := 13
  primaryConstraintValueOnSurface := 0
  primaryConstraintValueOffSurface := 2
  arbitraryMultiplierValue := 3
  determinedMultiplierValue := 0
  weakConstraintPoissonBracketValue := 2
  firstClassBracketResidual := 0
  secondClassMatrixZeroOne := 2
  secondClassMatrixOneZero := -2
  secondClassMatrixDeterminant := 4
  inverseSecondClassMatrixZeroOne := -1 / 2
  inverseSecondClassMatrixOneZero := 1 / 2
  observableOriginalPoissonBracket := 5
  observableFirstConstraintBracket := 1
  observableSecondConstraintBracket := 2
  firstConstraintTargetBracket := 3
  secondConstraintTargetBracket := 4
  modifiedBracketCorrection := 1
  modifiedObservableBracket := 4
  reducedSecondClassConstraintBracket := 0
  electromagneticDescriptorValue := 2
  electromagneticDescriptorDerivativeValue := 3
  electromagneticPrimaryMomentumOffSurface := 5
  electromagneticPrimaryMomentumOnSurface := 0
  electromagneticSpatialDivergenceOffSurface := 3
  electromagneticSpatialDivergenceOnSurface := 0
  electromagneticGeneratorOffSurface := 21
  electromagneticGeneratorOnPrimarySurface := 6
  electromagneticGeneratorOnCompletedSurface := 0
  electromagneticPrimarySecondaryBracket := 0
  electromagneticPrimaryHamiltonianBracket := 3
  electromagneticSecondaryHamiltonianBracket := 0
  coordinateDescriptorValue := 2
  coordinateDescriptorDerivativeValue := 3
  coordinatePrimaryValueOffSurface := 2
  coordinatePrimaryValueOnSurface := 0
  coordinateVelocityValue := 3
  coordinateVelocityFreeCoefficient := 4
  coordinateVelocityContributionOffSurface := 6
  coordinateVelocityContributionOnPrimarySurface := 0
  coordinateGeneratorBraceOffSurface := 10
  coordinateGeneratorBraceOnPrimarySurface := 4
  coordinateGeneratorOffSurface := -14
  coordinateGeneratorOnPrimarySurface := -8
  coordinatePrimaryHamiltonianBracketOffSurface := 4
  coordinateSecondaryConstraintOffSurface := 4
  coordinatePrimaryPrimaryBracketOnSurface := 0
  coordinateSecondarySecondaryBracketOnSurface := 0
  coordinateSecondaryPrimaryBracketOnSurface := 0
  sourceSpecificDerivationObtains := true
  singularLegendreMapEstablished := true
  primaryConstraintFamilySelected := true
  canonicalHamiltonianConstructed := true
  weakAndStrongHamiltonianScopesDistinct := true
  weakPoissonSubstitutionPermitted := false
  allPrimaryConstraintsIncluded := true
  generatedSecondaryConstraintsIncluded := true
  allCompletedConstraintsPreserved := true
  contradictionExcluded := true
  firstClassBracketsCloseWeakly := true
  secondClassBracketMatrixInvertible := true
  secondClassFamilyEven := true
  firstClassPrimaryMultipliersArbitrary := true
  secondClassMultipliersDetermined := true
  modifiedBracketObeysPoissonLaws := false
  secondClassConstraintsStrongAfterReduction := false
  modifiedBracketPreservesHamiltonEquations := false
  firstClassMotionsIntegrable := true
  supplementaryConditionsImposed := false
  arbitraryMotionReducedBySupplementaryConditions := false
  supplementaryConditionsPreserveIntegrability := false
  physicalGaugeIdentificationEstablished := false
  infiniteRelativisticFreedomFamily := false
  invariantVariationalIdentityEstablished := false
  generalizedBianchiIdentityEstablished := false
  invariantGeneratorFunctionGroupEstablished := false
  generatorHamiltonianBracketClosureEstablished := false
  generatorAmbiguousByQuadraticPrimaryTerms := false
  electromagneticGeneratorRequiresDescriptorDerivative := false
  coordinateGeneratorRequiresVelocityTerms := false
  coordinateVelocityContributionVanishesOnPrimarySurface := false
  fixedHamiltonianChosenGlobally := false
  coordinateChangeAwayFromInitialSurfaceChangesHamiltonian := false
  uniqueCanonicalSolutionForChosenHamiltonian := false
  operatorOrderingResolved := false
  firstClassQuantumStateConditionsAvailable := false
  secondClassRemovedBeforeQuantization := false
  multiplierOperatorsIntroduced := false
  quantumConstraintAlgebraConsistencyProved := false
  singularRegionFormulationAvailable := false
  covariantQuantizationReady := false

def physicalDirac1950SecondClassBracketReadout :
    PhysicalConstraintConsistencyReadout :=
  { physicalDirac1950IteratedConsistencyReadout with
      application := .diracSecondClassModifiedBracket
      derivation := .invertibleSecondClassMatrixAndModifiedPoissonBracket
      modifiedBracketObeysPoissonLaws := true
      secondClassConstraintsStrongAfterReduction := true
      modifiedBracketPreservesHamiltonEquations := true
      secondClassRemovedBeforeQuantization := true }

def physicalDirac1950SupplementaryReductionReadout :
    PhysicalConstraintConsistencyReadout :=
  { physicalDirac1950IteratedConsistencyReadout with
      application := .diracSupplementaryConditionReduction
      derivation := .supplementaryRestrictionOfArbitraryFirstClassMotion
      supplementaryConditionsImposed := true
      arbitraryMotionReducedBySupplementaryConditions := true
      supplementaryConditionsPreserveIntegrability := false }

def physicalDirac1950InstantFormReadout :
    PhysicalConstraintConsistencyReadout :=
  { physicalDirac1950IteratedConsistencyReadout with
      application := .diracInstantRelativisticForm
      derivation := .firstClassRelativisticDeformationCounting
      relativisticForm := .instant
      coordinateCount := 6
      phaseSpaceDimension := 12
      primaryConstraintCount := 4
      secondaryConstraintCount := 0
      completedConstraintCount := 4
      firstClassPrimaryCount := 4
      firstClassConstraintCount := 4
      secondClassConstraintCount := 0
      arbitraryMultiplierCount := 4
      determinedMultiplierCount := 0
      gaugeOrbitDimension := 4
      reducedPhysicalPhaseDimension := 4
      relativisticRequiredFreedomCount := 4 }

def physicalDirac1950PointFormReadout :
    PhysicalConstraintConsistencyReadout :=
  { physicalDirac1950InstantFormReadout with
      application := .diracPointRelativisticForm
      relativisticForm := .point }

def physicalDirac1950FrontFormReadout :
    PhysicalConstraintConsistencyReadout :=
  { physicalDirac1950InstantFormReadout with
      application := .diracFrontRelativisticForm
      relativisticForm := .front
      coordinateCount := 5
      phaseSpaceDimension := 10
      primaryConstraintCount := 3
      completedConstraintCount := 3
      firstClassPrimaryCount := 3
      firstClassConstraintCount := 3
      arbitraryMultiplierCount := 3
      gaugeOrbitDimension := 3
      reducedPhysicalPhaseDimension := 4
      initialSatisfiedConstraintCount := 3
      preservedConstraintCount := 3
      relativisticRequiredFreedomCount := 3 }

def physicalDirac1950SpacelikeSurfaceReadout :
    PhysicalConstraintConsistencyReadout :=
  { physicalDirac1950InstantFormReadout with
      application := .diracGeneralSpacelikeSurface
      relativisticForm := .generalSpacelikeSurface
      relativisticRequiredFreedomCount := 0
      infiniteRelativisticFreedomFamily := true }

def physicalDirac1950ConditionalQuantizationReadout :
    PhysicalConstraintConsistencyReadout :=
  { physicalDirac1950SecondClassBracketReadout with
      application := .diracConditionalQuantization
      derivation := .firstClassStateConditionsAndUnresolvedOperatorOrdering
      firstClassQuantumStateConditionsAvailable := true }

def physicalAndersonBergmann1951ElectromagneticReadout :
    PhysicalConstraintConsistencyReadout :=
  { physicalDirac1950IteratedConsistencyReadout with
      source := .andersonBergmann1951CovariantFieldConstraints
      application := .andersonBergmannElectromagneticGenerator
      derivation := .electromagneticBianchiPrimarySecondaryDescriptorGenerator
      primaryConstraintCount := 1
      secondaryConstraintCount := 1
      completedConstraintCount := 2
      firstClassPrimaryCount := 1
      firstClassConstraintCount := 2
      secondClassConstraintCount := 0
      arbitraryMultiplierCount := 1
      determinedMultiplierCount := 0
      reducedPhysicalPhaseDimension := 4
      consistencyTypeOneCount := 0
      consistencyTypeTwoCount := 1
      initialSatisfiedConstraintCount := 2
      preservedConstraintCount := 2
      invariantVariationalIdentityEstablished := true
      generalizedBianchiIdentityEstablished := true
      invariantGeneratorFunctionGroupEstablished := true
      generatorHamiltonianBracketClosureEstablished := true
      generatorAmbiguousByQuadraticPrimaryTerms := true
      electromagneticGeneratorRequiresDescriptorDerivative := true }

def physicalAndersonBergmann1951CoordinateReadout :
    PhysicalConstraintConsistencyReadout :=
  { physicalAndersonBergmann1951ElectromagneticReadout with
      application := .andersonBergmannCoordinateGenerator
      derivation := .coordinateBianchiVelocityDependentEightConstraintGenerator
      coordinateCount := 10
      phaseSpaceDimension := 20
      descriptorCount := 4
      descriptorConstraintUpperBound := 8
      primaryConstraintCount := 4
      secondaryConstraintCount := 4
      completedConstraintCount := 8
      firstClassPrimaryCount := 4
      firstClassConstraintCount := 8
      arbitraryMultiplierCount := 4
      gaugeOrbitDimension := 8
      initialSatisfiedConstraintCount := 8
      preservedConstraintCount := 8
      electromagneticGeneratorRequiresDescriptorDerivative := false
      coordinateGeneratorRequiresVelocityTerms := true
      coordinateVelocityContributionVanishesOnPrimarySurface := true }

def physicalAndersonBergmann1951UnsaturatedDescriptorBoundReadout :
    PhysicalConstraintConsistencyReadout :=
  { physicalAndersonBergmann1951ElectromagneticReadout with
      secondaryConstraintCount := 0
      completedConstraintCount := 1
      firstClassConstraintCount := 1
      gaugeOrbitDimension := 1
      reducedPhysicalPhaseDimension := 6
      initialSatisfiedConstraintCount := 1
      preservedConstraintCount := 1 }

def physicalAndersonBergmann1951QualifiedInitialValueReadout :
    PhysicalConstraintConsistencyReadout :=
  { physicalAndersonBergmann1951CoordinateReadout with
      application := .andersonBergmannQualifiedInitialValue
      derivation :=
        .globallyChosenHamiltonianPreservedInitialDataAndSingularScope
      fixedHamiltonianChosenGlobally := true
      coordinateChangeAwayFromInitialSurfaceChangesHamiltonian := true
      uniqueCanonicalSolutionForChosenHamiltonian := true }

def PhysicalCommonConstraintConsistencyAt
    (readout : PhysicalConstraintConsistencyReadout) : Prop :=
  directConstraintConsistencyModel.NonvacuousConstraintConsistencyCompletionAt ∧
    readout.sourceSpecificDerivationObtains = true ∧
      0 < readout.primaryConstraintCount ∧
        readout.primaryConstraintFamilySelected = true ∧
          readout.singularLegendreMapEstablished = true ∧
            readout.canonicalHamiltonianConstructed = true ∧
              readout.completedConstraintCount =
                  readout.primaryConstraintCount +
                    readout.secondaryConstraintCount ∧
                readout.completedConstraintCount =
                    readout.firstClassConstraintCount +
                      readout.secondClassConstraintCount ∧
                  readout.arbitraryMultiplierCount =
                      readout.firstClassPrimaryCount ∧
                    readout.determinedMultiplierCount =
                        readout.secondClassConstraintCount ∧
                      readout.phaseSpaceDimension =
                          2 * readout.coordinateCount ∧
                        readout.reducedPhysicalPhaseDimension +
                            2 * readout.firstClassConstraintCount +
                              readout.secondClassConstraintCount =
                                readout.phaseSpaceDimension ∧
                          readout.allPrimaryConstraintsIncluded = true ∧
                            readout.generatedSecondaryConstraintsIncluded =
                                true ∧
                              readout.allCompletedConstraintsPreserved = true ∧
                                readout.initialSatisfiedConstraintCount =
                                    readout.completedConstraintCount ∧
                                  readout.preservedConstraintCount =
                                      readout.completedConstraintCount ∧
                                    0 < readout.preservationStepCount ∧
                                      readout.consistencyTypeFourCount = 0 ∧
                                        readout.contradictionExcluded = true ∧
                                          readout.firstClassBracketsCloseWeakly =
                                              true ∧
                                            readout.physicalGaugeIdentificationEstablished =
                                              false

def PhysicalDiracHamiltonianAt
    (readout : PhysicalConstraintConsistencyReadout) : Prop :=
  readout.source = .dirac1950GeneralizedHamiltonianDynamics ∧
    PhysicalCommonConstraintConsistencyAt readout ∧
      readout.weakTotalHamiltonianValue =
          readout.weakCanonicalHamiltonianValue ∧
        readout.primaryConstraintValueOnSurface = 0 ∧
          0 < readout.primaryConstraintValueOffSurface ∧
            readout.shellTotalHamiltonianValue =
                readout.shellCanonicalHamiltonianValue +
                  readout.arbitraryMultiplierValue *
                    readout.primaryConstraintValueOffSurface ∧
              readout.weakAndStrongHamiltonianScopesDistinct = true ∧
                readout.weakConstraintPoissonBracketValue ≠ 0 ∧
                  readout.weakPoissonSubstitutionPermitted = false

def PhysicalDiracConsistencyCoreAt
    (readout : PhysicalConstraintConsistencyReadout) : Prop :=
  PhysicalDiracHamiltonianAt readout ∧
    readout.consistencyTypeOneCount = readout.determinedMultiplierCount ∧
      readout.consistencyTypeTwoCount = readout.secondaryConstraintCount ∧
        0 < readout.consistencyTypeThreeCount ∧
          0 < readout.firstClassPrimaryCount ∧
            0 < readout.secondClassConstraintCount ∧
              readout.firstClassPrimaryMultipliersArbitrary = true ∧
                readout.secondClassMultipliersDetermined = true ∧
                  readout.determinedMultiplierValue = 0 ∧
                    readout.gaugeOrbitDimension =
                      readout.firstClassConstraintCount

def PhysicalDiracIteratedConsistencyAt
    (readout : PhysicalConstraintConsistencyReadout) : Prop :=
  PhysicalDiracConsistencyCoreAt readout ∧
    readout.application = .diracSingularHamiltonianCompletion ∧
      readout.derivation =
        .singularLegendreWeakStrongHamiltonianAndIteratedConsistency

def PhysicalDiracModifiedBracketCoreAt
    (readout : PhysicalConstraintConsistencyReadout) : Prop :=
  PhysicalDiracConsistencyCoreAt readout ∧
    readout.secondClassFamilyEven = true ∧
      readout.secondClassConstraintCount = 2 ∧
        readout.secondClassBracketMatrixInvertible = true ∧
          readout.secondClassMatrixOneZero =
              -readout.secondClassMatrixZeroOne ∧
            readout.secondClassMatrixDeterminant =
                -(readout.secondClassMatrixZeroOne *
                  readout.secondClassMatrixOneZero) ∧
              readout.secondClassMatrixZeroOne *
                  readout.inverseSecondClassMatrixOneZero = 1 ∧
                readout.secondClassMatrixOneZero *
                    readout.inverseSecondClassMatrixZeroOne = 1 ∧
                  readout.modifiedBracketCorrection =
                      readout.observableFirstConstraintBracket *
                          readout.inverseSecondClassMatrixZeroOne *
                            readout.secondConstraintTargetBracket +
                        readout.observableSecondConstraintBracket *
                          readout.inverseSecondClassMatrixOneZero *
                            readout.firstConstraintTargetBracket ∧
                    readout.modifiedObservableBracket =
                        readout.observableOriginalPoissonBracket -
                          readout.modifiedBracketCorrection ∧
                      readout.reducedSecondClassConstraintBracket = 0 ∧
                        readout.modifiedBracketObeysPoissonLaws = true ∧
                          readout.secondClassConstraintsStrongAfterReduction =
                              true ∧
                            readout.modifiedBracketPreservesHamiltonEquations =
                              true

def PhysicalDiracSecondClassBracketAt
    (readout : PhysicalConstraintConsistencyReadout) : Prop :=
  PhysicalDiracModifiedBracketCoreAt readout ∧
    readout.application = .diracSecondClassModifiedBracket ∧
      readout.derivation =
        .invertibleSecondClassMatrixAndModifiedPoissonBracket

def PhysicalDiracSupplementaryReductionAt
    (readout : PhysicalConstraintConsistencyReadout) : Prop :=
  PhysicalDiracConsistencyCoreAt readout ∧
    readout.application = .diracSupplementaryConditionReduction ∧
      readout.derivation =
          .supplementaryRestrictionOfArbitraryFirstClassMotion ∧
        readout.supplementaryConditionsImposed = true ∧
          readout.arbitraryMotionReducedBySupplementaryConditions = true ∧
            readout.supplementaryConditionsPreserveIntegrability = false

def PhysicalDiracRelativisticFormAt
    (readout : PhysicalConstraintConsistencyReadout) : Prop :=
  readout.source = .dirac1950GeneralizedHamiltonianDynamics ∧
    PhysicalCommonConstraintConsistencyAt readout ∧
      readout.derivation = .firstClassRelativisticDeformationCounting ∧
        readout.secondClassConstraintCount = 0 ∧
          readout.firstClassPrimaryMultipliersArbitrary = true ∧
            readout.gaugeOrbitDimension =
                readout.firstClassConstraintCount ∧
              match readout.relativisticForm with
              | .notSelected => False
              | .instant =>
                  readout.application = .diracInstantRelativisticForm ∧
                    readout.relativisticRequiredFreedomCount = 4 ∧
                      readout.firstClassConstraintCount = 4 ∧
                        readout.infiniteRelativisticFreedomFamily = false
              | .point =>
                  readout.application = .diracPointRelativisticForm ∧
                    readout.relativisticRequiredFreedomCount = 4 ∧
                      readout.firstClassConstraintCount = 4 ∧
                        readout.infiniteRelativisticFreedomFamily = false
              | .front =>
                  readout.application = .diracFrontRelativisticForm ∧
                    readout.relativisticRequiredFreedomCount = 3 ∧
                      readout.firstClassConstraintCount = 3 ∧
                        readout.infiniteRelativisticFreedomFamily = false
              | .generalSpacelikeSurface =>
                  readout.application = .diracGeneralSpacelikeSurface ∧
                    readout.relativisticRequiredFreedomCount = 0 ∧
                      readout.infiniteRelativisticFreedomFamily = true

def PhysicalDiracConditionalQuantizationAt
    (readout : PhysicalConstraintConsistencyReadout) : Prop :=
  PhysicalDiracModifiedBracketCoreAt readout ∧
    readout.application = .diracConditionalQuantization ∧
      readout.derivation =
          .firstClassStateConditionsAndUnresolvedOperatorOrdering ∧
        readout.secondClassRemovedBeforeQuantization = true ∧
          readout.firstClassQuantumStateConditionsAvailable = true ∧
            readout.multiplierOperatorsIntroduced = false ∧
              readout.operatorOrderingResolved = false ∧
                readout.quantumConstraintAlgebraConsistencyProved = false

def PhysicalAndersonBergmannInvariantCompletionAt
    (readout : PhysicalConstraintConsistencyReadout) : Prop :=
  readout.source = .andersonBergmann1951CovariantFieldConstraints ∧
    PhysicalCommonConstraintConsistencyAt readout ∧
      readout.invariantVariationalIdentityEstablished = true ∧
        readout.generalizedBianchiIdentityEstablished = true ∧
          0 < readout.descriptorCount ∧
            readout.descriptorConstraintUpperBound =
                readout.descriptorCount *
                  (readout.descriptorTimeDerivativeOrder + 1) ∧
              readout.completedConstraintCount ≤
                  readout.descriptorConstraintUpperBound ∧
                readout.invariantGeneratorFunctionGroupEstablished = true ∧
                  readout.generatorHamiltonianBracketClosureEstablished = true ∧
                    readout.generatorAmbiguousByQuadraticPrimaryTerms = true

def PhysicalAndersonBergmannElectromagneticAt
    (readout : PhysicalConstraintConsistencyReadout) : Prop :=
  PhysicalAndersonBergmannInvariantCompletionAt readout ∧
    readout.application = .andersonBergmannElectromagneticGenerator ∧
      readout.derivation =
          .electromagneticBianchiPrimarySecondaryDescriptorGenerator ∧
        readout.descriptorCount = 1 ∧
          readout.descriptorTimeDerivativeOrder = 1 ∧
            readout.primaryConstraintCount = 1 ∧
              readout.secondaryConstraintCount = 1 ∧
                readout.completedConstraintCount = 2 ∧
                  readout.electromagneticPrimaryMomentumOnSurface = 0 ∧
                    readout.electromagneticSpatialDivergenceOnSurface = 0 ∧
                      readout.electromagneticGeneratorOffSurface =
                          readout.electromagneticSpatialDivergenceOffSurface *
                              readout.electromagneticDescriptorValue +
                            readout.electromagneticPrimaryMomentumOffSurface *
                              readout.electromagneticDescriptorDerivativeValue ∧
                        readout.electromagneticGeneratorOnPrimarySurface =
                            readout.electromagneticSpatialDivergenceOffSurface *
                              readout.electromagneticDescriptorValue ∧
                          readout.electromagneticGeneratorOnCompletedSurface =
                              0 ∧
                            readout.electromagneticPrimarySecondaryBracket =
                                0 ∧
                              readout.electromagneticPrimaryHamiltonianBracket =
                                  readout.electromagneticSpatialDivergenceOffSurface ∧
                                readout.electromagneticSecondaryHamiltonianBracket =
                                    0 ∧
                                  readout.electromagneticBracketClosureCount =
                                      3 ∧
                                    readout.electromagneticGeneratorRequiresDescriptorDerivative =
                                      true

def PhysicalAndersonBergmannCoordinateCoreAt
    (readout : PhysicalConstraintConsistencyReadout) : Prop :=
  PhysicalAndersonBergmannInvariantCompletionAt readout ∧
    readout.descriptorCount = 4 ∧
      readout.descriptorTimeDerivativeOrder = 1 ∧
        readout.primaryConstraintCount = 4 ∧
          readout.secondaryConstraintCount = 4 ∧
            readout.completedConstraintCount = 8 ∧
              readout.coordinatePrimaryValueOnSurface = 0 ∧
                readout.coordinateVelocityContributionOffSurface =
                    readout.coordinatePrimaryValueOffSurface *
                      readout.coordinateVelocityValue ∧
                  readout.coordinateGeneratorBraceOffSurface =
                      readout.coordinateVelocityFreeCoefficient +
                        readout.coordinateVelocityContributionOffSurface ∧
                    readout.coordinateGeneratorOffSurface =
                        readout.coordinatePrimaryValueOffSurface *
                            readout.coordinateDescriptorDerivativeValue -
                          readout.coordinateGeneratorBraceOffSurface *
                            readout.coordinateDescriptorValue ∧
                      readout.coordinateVelocityContributionOnPrimarySurface =
                          readout.coordinatePrimaryValueOnSurface *
                            readout.coordinateVelocityValue ∧
                        readout.coordinateGeneratorBraceOnPrimarySurface =
                            readout.coordinateVelocityFreeCoefficient ∧
                          readout.coordinateGeneratorOnPrimarySurface =
                              -readout.coordinateGeneratorBraceOnPrimarySurface *
                                readout.coordinateDescriptorValue ∧
                            readout.coordinatePrimaryHamiltonianBracketOffSurface =
                                readout.coordinateSecondaryConstraintOffSurface ∧
                              readout.coordinatePrimaryPrimaryBracketOnSurface =
                                  0 ∧
                                readout.coordinateSecondarySecondaryBracketOnSurface =
                                    0 ∧
                                  readout.coordinateSecondaryPrimaryBracketOnSurface =
                                      0 ∧
                                    readout.coordinateBracketClosureCount = 3 ∧
                                      readout.coordinateGeneratorRequiresVelocityTerms =
                                          true ∧
                                        readout.coordinateVelocityContributionVanishesOnPrimarySurface =
                                          true

def PhysicalAndersonBergmannCoordinateAt
    (readout : PhysicalConstraintConsistencyReadout) : Prop :=
  PhysicalAndersonBergmannCoordinateCoreAt readout ∧
    readout.application = .andersonBergmannCoordinateGenerator ∧
      readout.derivation =
        .coordinateBianchiVelocityDependentEightConstraintGenerator

def PhysicalAndersonBergmannQualifiedInitialValueAt
    (readout : PhysicalConstraintConsistencyReadout) : Prop :=
  PhysicalAndersonBergmannCoordinateCoreAt readout ∧
    readout.application = .andersonBergmannQualifiedInitialValue ∧
      readout.derivation =
          .globallyChosenHamiltonianPreservedInitialDataAndSingularScope ∧
        0 < readout.chosenHamiltonianRegionCount ∧
          readout.fixedHamiltonianChosenGlobally = true ∧
            readout.canonicalSolutionCount = 1 ∧
              readout.uniqueCanonicalSolutionForChosenHamiltonian = true ∧
                readout.coordinateChangeAwayFromInitialSurfaceChangesHamiltonian =
                    true ∧
                  readout.singularRegionFormulationAvailable = false ∧
                    readout.covariantQuantizationReady = false

def PhysicalSourceConstraintConsistencyAt
    (source : PhysicalConstraintSource)
    (readout : PhysicalConstraintConsistencyReadout) : Prop :=
  readout.source = source ∧
    ((source = .dirac1950GeneralizedHamiltonianDynamics ∧
        (PhysicalDiracIteratedConsistencyAt readout ∨
          PhysicalDiracSecondClassBracketAt readout ∨
          PhysicalDiracSupplementaryReductionAt readout ∨
          PhysicalDiracRelativisticFormAt readout ∨
          PhysicalDiracConditionalQuantizationAt readout)) ∨
      (source = .andersonBergmann1951CovariantFieldConstraints ∧
        (PhysicalAndersonBergmannElectromagneticAt readout ∨
          PhysicalAndersonBergmannCoordinateAt readout ∨
          PhysicalAndersonBergmannQualifiedInitialValueAt readout)))

def physicalConstraintInterpretationPossibility :
    PossibilityStatusContext
      PhysicalConstraintInterpretiveClaim PhysicalConstraintSource where
  consideredPossibleAt := fun _ _ => True

def physicalConstraintInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalConstraintInterpretiveClaim PhysicalConstraintSource where
  establishedAt := fun claim _ =>
    claim = .selectedSourceConstraintCompletionIsEstablished

def physicalDiracCollapsedWeakStrongHamiltonianControl :=
  { physicalDirac1950IteratedConsistencyReadout with
      shellTotalHamiltonianValue := 7 }

def physicalDiracWeakPoissonSubstitutionControl :=
  { physicalDirac1950IteratedConsistencyReadout with
      weakPoissonSubstitutionPermitted := true }

def physicalDiracPrimaryNotIncludedControl :=
  { physicalDirac1950IteratedConsistencyReadout with
      allPrimaryConstraintsIncluded := false }

def physicalDiracSecondaryNotGeneratedControl :=
  { physicalDirac1950IteratedConsistencyReadout with
      generatedSecondaryConstraintsIncluded := false }

def physicalDiracCompletedConstraintNotPreservedControl :=
  { physicalDirac1950IteratedConsistencyReadout with
      allCompletedConstraintsPreserved := false }

def physicalDiracContradictoryConsistencyControl :=
  { physicalDirac1950IteratedConsistencyReadout with
      consistencyTypeFourCount := 1
      contradictionExcluded := false }

def physicalDiracFirstClassMultiplierFixedControl :=
  { physicalDirac1950IteratedConsistencyReadout with
      firstClassPrimaryMultipliersArbitrary := false }

def physicalDiracSecondClassMultiplierArbitraryControl :=
  { physicalDirac1950IteratedConsistencyReadout with
      secondClassMultipliersDetermined := false }

def physicalDiracPhysicalGaugeIdentificationClaimedControl :=
  { physicalDirac1950IteratedConsistencyReadout with
      physicalGaugeIdentificationEstablished := true }

def physicalDiracSingularSecondClassMatrixControl :=
  { physicalDirac1950SecondClassBracketReadout with
      secondClassMatrixZeroOne := 0
      secondClassMatrixOneZero := 0
      secondClassMatrixDeterminant := 0
      secondClassBracketMatrixInvertible := false }

def physicalDiracWrongSecondClassInverseControl :=
  { physicalDirac1950SecondClassBracketReadout with
      inverseSecondClassMatrixZeroOne := 1 / 2 }

def physicalDiracWrongModifiedBracketCorrectionControl :=
  { physicalDirac1950SecondClassBracketReadout with
      modifiedBracketCorrection := -1 }

def physicalDiracWrongModifiedObservableBracketControl :=
  { physicalDirac1950SecondClassBracketReadout with
      modifiedObservableBracket := 5 }

def physicalDiracSecondClassBracketNotStronglyZeroControl :=
  { physicalDirac1950SecondClassBracketReadout with
      reducedSecondClassConstraintBracket := 2 }

def physicalDiracSupplementaryIntegrabilityClaimedControl :=
  { physicalDirac1950SupplementaryReductionReadout with
      supplementaryConditionsPreserveIntegrability := true }

def physicalDiracWrongInstantFreedomCountControl :=
  { physicalDirac1950InstantFormReadout with
      relativisticRequiredFreedomCount := 3 }

def physicalDiracPointClaimedInstantFormControl :=
  { physicalDirac1950PointFormReadout with
      relativisticForm := .instant }

def physicalDiracWrongFrontFreedomCountControl :=
  { physicalDirac1950FrontFormReadout with
      relativisticRequiredFreedomCount := 4 }

def physicalDiracSpacelikeSurfaceClaimedFiniteControl :=
  { physicalDirac1950SpacelikeSurfaceReadout with
      infiniteRelativisticFreedomFamily := false }

def physicalDiracOperatorOrderingClaimedResolvedControl :=
  { physicalDirac1950ConditionalQuantizationReadout with
      operatorOrderingResolved := true }

def physicalDiracSecondClassNotRemovedBeforeQuantizationControl :=
  { physicalDirac1950ConditionalQuantizationReadout with
      secondClassRemovedBeforeQuantization := false }

def physicalDiracMultiplierOperatorIntroducedControl :=
  { physicalDirac1950ConditionalQuantizationReadout with
      multiplierOperatorsIntroduced := true }

def physicalDiracQuantumConsistencyClaimedProvedControl :=
  { physicalDirac1950ConditionalQuantizationReadout with
      quantumConstraintAlgebraConsistencyProved := true }

def physicalAndersonBergmannWrongDescriptorBoundControl :=
  { physicalAndersonBergmann1951ElectromagneticReadout with
      descriptorConstraintUpperBound := 1 }

def physicalAndersonBergmannGeneratorClosureWithoutPreservationControl :=
  { physicalAndersonBergmann1951ElectromagneticReadout with
      allCompletedConstraintsPreserved := false }

def physicalAndersonBergmannMissingDescriptorDerivativeControl :=
  { physicalAndersonBergmann1951ElectromagneticReadout with
      electromagneticGeneratorRequiresDescriptorDerivative := false }

def physicalAndersonBergmannWrongElectromagneticGeneratorControl :=
  { physicalAndersonBergmann1951ElectromagneticReadout with
      electromagneticGeneratorOffSurface := 6 }

def physicalAndersonBergmannWrongPrimaryHamiltonianBracketControl :=
  { physicalAndersonBergmann1951ElectromagneticReadout with
      electromagneticPrimaryHamiltonianBracket := 0 }

def physicalAndersonBergmannElectromagneticSecondaryOmittedControl :=
  { physicalAndersonBergmann1951ElectromagneticReadout with
      secondaryConstraintCount := 0
      completedConstraintCount := 1 }

def physicalAndersonBergmannWrongCoordinateConstraintCountControl :=
  { physicalAndersonBergmann1951CoordinateReadout with
      completedConstraintCount := 4 }

def physicalAndersonBergmannCoordinateVelocityTermErasedControl :=
  { physicalAndersonBergmann1951CoordinateReadout with
      coordinateVelocityContributionOffSurface := 0 }

def physicalAndersonBergmannCoordinateVelocityTermSurvivesOnSurfaceControl :=
  { physicalAndersonBergmann1951CoordinateReadout with
      coordinateVelocityContributionOnPrimarySurface := 6 }

def physicalAndersonBergmannWrongCoordinateGeneratorControl :=
  { physicalAndersonBergmann1951CoordinateReadout with
      coordinateGeneratorOffSurface := -8 }

def physicalAndersonBergmannWrongCoordinateSecondaryControl :=
  { physicalAndersonBergmann1951CoordinateReadout with
      coordinateSecondaryConstraintOffSurface := 0 }

def physicalAndersonBergmannMissingGlobalHamiltonianChoiceControl :=
  { physicalAndersonBergmann1951QualifiedInitialValueReadout with
      fixedHamiltonianChosenGlobally := false }

def physicalAndersonBergmannCoordinateChangeKeepsHamiltonianControl :=
  { physicalAndersonBergmann1951QualifiedInitialValueReadout with
      coordinateChangeAwayFromInitialSurfaceChangesHamiltonian := false }

def physicalAndersonBergmannQuantizationClaimedReadyControl :=
  { physicalAndersonBergmann1951QualifiedInitialValueReadout with
      covariantQuantizationReady := true }

def physicalAndersonBergmannSingularRegionClaimedResolvedControl :=
  { physicalAndersonBergmann1951QualifiedInitialValueReadout with
      singularRegionFormulationAvailable := true }

theorem physical_dirac_iterated_constraint_completion_is_nonvacuous :
    PhysicalDiracIteratedConsistencyAt
      physicalDirac1950IteratedConsistencyReadout := by
  norm_num [PhysicalDiracIteratedConsistencyAt,
    PhysicalDiracConsistencyCoreAt, PhysicalDiracHamiltonianAt,
    PhysicalCommonConstraintConsistencyAt,
    physicalDirac1950IteratedConsistencyReadout,
    direct_model_exhibits_nonvacuous_constraint_consistency_completion]

theorem physical_dirac_second_class_modified_bracket_is_nonvacuous :
    PhysicalDiracSecondClassBracketAt
      physicalDirac1950SecondClassBracketReadout := by
  norm_num [PhysicalDiracSecondClassBracketAt,
    PhysicalDiracModifiedBracketCoreAt, PhysicalDiracConsistencyCoreAt,
    PhysicalDiracHamiltonianAt, PhysicalCommonConstraintConsistencyAt,
    physicalDirac1950SecondClassBracketReadout,
    physicalDirac1950IteratedConsistencyReadout,
    direct_model_exhibits_nonvacuous_constraint_consistency_completion]

theorem physical_dirac_supplementary_motion_reduction_is_nonvacuous :
    PhysicalDiracSupplementaryReductionAt
      physicalDirac1950SupplementaryReductionReadout := by
  norm_num [PhysicalDiracSupplementaryReductionAt,
    PhysicalDiracConsistencyCoreAt, PhysicalDiracHamiltonianAt,
    PhysicalCommonConstraintConsistencyAt,
    physicalDirac1950SupplementaryReductionReadout,
    physicalDirac1950IteratedConsistencyReadout,
    direct_model_exhibits_nonvacuous_constraint_consistency_completion]

theorem physical_dirac_instant_relativistic_form_is_nonvacuous :
    PhysicalDiracRelativisticFormAt physicalDirac1950InstantFormReadout := by
  norm_num [PhysicalDiracRelativisticFormAt,
    PhysicalCommonConstraintConsistencyAt,
    physicalDirac1950InstantFormReadout,
    physicalDirac1950IteratedConsistencyReadout,
    direct_model_exhibits_nonvacuous_constraint_consistency_completion]

theorem physical_dirac_point_relativistic_form_is_nonvacuous :
    PhysicalDiracRelativisticFormAt physicalDirac1950PointFormReadout := by
  norm_num [PhysicalDiracRelativisticFormAt,
    PhysicalCommonConstraintConsistencyAt,
    physicalDirac1950PointFormReadout, physicalDirac1950InstantFormReadout,
    physicalDirac1950IteratedConsistencyReadout,
    direct_model_exhibits_nonvacuous_constraint_consistency_completion]

theorem physical_dirac_front_relativistic_form_is_nonvacuous :
    PhysicalDiracRelativisticFormAt physicalDirac1950FrontFormReadout := by
  norm_num [PhysicalDiracRelativisticFormAt,
    PhysicalCommonConstraintConsistencyAt,
    physicalDirac1950FrontFormReadout, physicalDirac1950InstantFormReadout,
    physicalDirac1950IteratedConsistencyReadout,
    direct_model_exhibits_nonvacuous_constraint_consistency_completion]

theorem physical_dirac_general_spacelike_surface_is_nonvacuous :
    PhysicalDiracRelativisticFormAt physicalDirac1950SpacelikeSurfaceReadout := by
  norm_num [PhysicalDiracRelativisticFormAt,
    PhysicalCommonConstraintConsistencyAt,
    physicalDirac1950SpacelikeSurfaceReadout,
    physicalDirac1950InstantFormReadout,
    physicalDirac1950IteratedConsistencyReadout,
    direct_model_exhibits_nonvacuous_constraint_consistency_completion]

theorem physical_dirac_conditional_quantization_boundary_is_nonvacuous :
    PhysicalDiracConditionalQuantizationAt
      physicalDirac1950ConditionalQuantizationReadout := by
  norm_num [PhysicalDiracConditionalQuantizationAt,
    PhysicalDiracModifiedBracketCoreAt, PhysicalDiracConsistencyCoreAt,
    PhysicalDiracHamiltonianAt, PhysicalCommonConstraintConsistencyAt,
    physicalDirac1950ConditionalQuantizationReadout,
    physicalDirac1950SecondClassBracketReadout,
    physicalDirac1950IteratedConsistencyReadout,
    direct_model_exhibits_nonvacuous_constraint_consistency_completion]

theorem physical_anderson_bergmann_electromagnetic_generator_is_nonvacuous :
    PhysicalAndersonBergmannElectromagneticAt
      physicalAndersonBergmann1951ElectromagneticReadout := by
  norm_num [PhysicalAndersonBergmannElectromagneticAt,
    PhysicalAndersonBergmannInvariantCompletionAt,
    PhysicalCommonConstraintConsistencyAt,
    physicalAndersonBergmann1951ElectromagneticReadout,
    physicalDirac1950IteratedConsistencyReadout,
    direct_model_exhibits_nonvacuous_constraint_consistency_completion]

theorem physical_anderson_bergmann_unsaturated_descriptor_bound_is_nonvacuous :
    PhysicalAndersonBergmannInvariantCompletionAt
      physicalAndersonBergmann1951UnsaturatedDescriptorBoundReadout := by
  norm_num [PhysicalAndersonBergmannInvariantCompletionAt,
    PhysicalCommonConstraintConsistencyAt,
    physicalAndersonBergmann1951UnsaturatedDescriptorBoundReadout,
    physicalAndersonBergmann1951ElectromagneticReadout,
    physicalDirac1950IteratedConsistencyReadout,
    direct_model_exhibits_nonvacuous_constraint_consistency_completion]

theorem physical_anderson_bergmann_coordinate_generator_is_nonvacuous :
    PhysicalAndersonBergmannCoordinateAt
      physicalAndersonBergmann1951CoordinateReadout := by
  norm_num [PhysicalAndersonBergmannCoordinateAt,
    PhysicalAndersonBergmannCoordinateCoreAt,
    PhysicalAndersonBergmannInvariantCompletionAt,
    PhysicalCommonConstraintConsistencyAt,
    physicalAndersonBergmann1951CoordinateReadout,
    physicalAndersonBergmann1951ElectromagneticReadout,
    physicalDirac1950IteratedConsistencyReadout,
    direct_model_exhibits_nonvacuous_constraint_consistency_completion]

theorem physical_anderson_bergmann_qualified_initial_value_is_nonvacuous :
    PhysicalAndersonBergmannQualifiedInitialValueAt
      physicalAndersonBergmann1951QualifiedInitialValueReadout := by
  norm_num [PhysicalAndersonBergmannQualifiedInitialValueAt,
    PhysicalAndersonBergmannCoordinateCoreAt,
    PhysicalAndersonBergmannInvariantCompletionAt,
    PhysicalCommonConstraintConsistencyAt,
    physicalAndersonBergmann1951QualifiedInitialValueReadout,
    physicalAndersonBergmann1951CoordinateReadout,
    physicalAndersonBergmann1951ElectromagneticReadout,
    physicalDirac1950IteratedConsistencyReadout,
    direct_model_exhibits_nonvacuous_constraint_consistency_completion]

theorem
    dirac_weak_surface_hamiltonian_does_not_authorize_strong_poisson_substitution :
    PhysicalDiracHamiltonianAt physicalDirac1950IteratedConsistencyReadout ∧
      physicalDirac1950IteratedConsistencyReadout.weakTotalHamiltonianValue =
          7 ∧
        physicalDirac1950IteratedConsistencyReadout.shellTotalHamiltonianValue =
            13 ∧
          physicalDirac1950IteratedConsistencyReadout.primaryConstraintValueOnSurface =
              0 ∧
            physicalDirac1950IteratedConsistencyReadout.primaryConstraintValueOffSurface =
                2 ∧
              physicalDirac1950IteratedConsistencyReadout.weakConstraintPoissonBracketValue =
                  2 ∧
                ¬PhysicalDiracHamiltonianAt
                    physicalDiracCollapsedWeakStrongHamiltonianControl ∧
                  ¬PhysicalDiracHamiltonianAt
                      physicalDiracWeakPoissonSubstitutionControl ∧
                    ¬PhysicalDiracHamiltonianAt
                        physicalDiracPrimaryNotIncludedControl ∧
                      ¬PhysicalDiracHamiltonianAt
                        physicalDiracPhysicalGaugeIdentificationClaimedControl := by
  refine
    ⟨physical_dirac_iterated_constraint_completion_is_nonvacuous.1.1,
      rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalDiracHamiltonianAt,
      PhysicalCommonConstraintConsistencyAt,
      physicalDiracCollapsedWeakStrongHamiltonianControl,
      physicalDiracWeakPoissonSubstitutionControl,
      physicalDiracPrimaryNotIncludedControl,
      physicalDiracPhysicalGaugeIdentificationClaimedControl,
      physicalDirac1950IteratedConsistencyReadout]

theorem
    dirac_iterated_consistency_distinguishes_secondary_constraints_contradictions_and_multipliers :
    PhysicalDiracConsistencyCoreAt physicalDirac1950IteratedConsistencyReadout ∧
      physicalDirac1950IteratedConsistencyReadout.primaryConstraintCount = 3 ∧
        physicalDirac1950IteratedConsistencyReadout.secondaryConstraintCount =
            1 ∧
          physicalDirac1950IteratedConsistencyReadout.completedConstraintCount =
              4 ∧
            physicalDirac1950IteratedConsistencyReadout.arbitraryMultiplierCount =
                1 ∧
              physicalDirac1950IteratedConsistencyReadout.determinedMultiplierCount =
                  2 ∧
                physicalDirac1950IteratedConsistencyReadout.consistencyTypeFourCount =
                    0 ∧
                  ¬PhysicalDiracConsistencyCoreAt
                      physicalDiracSecondaryNotGeneratedControl ∧
                    ¬PhysicalDiracConsistencyCoreAt
                        physicalDiracCompletedConstraintNotPreservedControl ∧
                      ¬PhysicalDiracConsistencyCoreAt
                          physicalDiracContradictoryConsistencyControl ∧
                        ¬PhysicalDiracConsistencyCoreAt
                            physicalDiracFirstClassMultiplierFixedControl ∧
                          ¬PhysicalDiracConsistencyCoreAt
                            physicalDiracSecondClassMultiplierArbitraryControl := by
  refine
    ⟨physical_dirac_iterated_constraint_completion_is_nonvacuous.1,
      rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalDiracConsistencyCoreAt,
      PhysicalDiracHamiltonianAt, PhysicalCommonConstraintConsistencyAt,
      physicalDiracSecondaryNotGeneratedControl,
      physicalDiracCompletedConstraintNotPreservedControl,
      physicalDiracContradictoryConsistencyControl,
      physicalDiracFirstClassMultiplierFixedControl,
      physicalDiracSecondClassMultiplierArbitraryControl,
      physicalDirac1950IteratedConsistencyReadout]

theorem
    dirac_second_class_reduction_requires_inverse_constraint_matrix_and_changes_brackets :
    PhysicalDiracSecondClassBracketAt physicalDirac1950SecondClassBracketReadout ∧
      physicalDirac1950SecondClassBracketReadout.secondClassMatrixDeterminant =
          4 ∧
        physicalDirac1950SecondClassBracketReadout.inverseSecondClassMatrixZeroOne =
            -1 / 2 ∧
          physicalDirac1950SecondClassBracketReadout.inverseSecondClassMatrixOneZero =
              1 / 2 ∧
            physicalDirac1950SecondClassBracketReadout.observableOriginalPoissonBracket =
                5 ∧
              physicalDirac1950SecondClassBracketReadout.modifiedBracketCorrection =
                  1 ∧
                physicalDirac1950SecondClassBracketReadout.modifiedObservableBracket =
                    4 ∧
                  physicalDirac1950SecondClassBracketReadout.reducedSecondClassConstraintBracket =
                      0 ∧
                    ¬PhysicalDiracSecondClassBracketAt
                        physicalDiracSingularSecondClassMatrixControl ∧
                      ¬PhysicalDiracSecondClassBracketAt
                          physicalDiracWrongSecondClassInverseControl ∧
                        ¬PhysicalDiracSecondClassBracketAt
                            physicalDiracWrongModifiedBracketCorrectionControl ∧
                          ¬PhysicalDiracSecondClassBracketAt
                              physicalDiracWrongModifiedObservableBracketControl ∧
                            ¬PhysicalDiracSecondClassBracketAt
                              physicalDiracSecondClassBracketNotStronglyZeroControl := by
  refine
    ⟨physical_dirac_second_class_modified_bracket_is_nonvacuous,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalDiracSecondClassBracketAt,
      PhysicalDiracModifiedBracketCoreAt, PhysicalDiracConsistencyCoreAt,
      PhysicalDiracHamiltonianAt, PhysicalCommonConstraintConsistencyAt,
      physicalDiracSingularSecondClassMatrixControl,
      physicalDiracWrongSecondClassInverseControl,
      physicalDiracWrongModifiedBracketCorrectionControl,
      physicalDiracWrongModifiedObservableBracketControl,
      physicalDiracSecondClassBracketNotStronglyZeroControl,
      physicalDirac1950SecondClassBracketReadout,
      physicalDirac1950IteratedConsistencyReadout]

theorem
    dirac_supplementary_conditions_reduce_multiplier_freedom_without_preserving_integrability :
    PhysicalDiracSupplementaryReductionAt
        physicalDirac1950SupplementaryReductionReadout ∧
      physicalDirac1950SupplementaryReductionReadout.supplementaryConditionsImposed =
          true ∧
        physicalDirac1950SupplementaryReductionReadout.arbitraryMotionReducedBySupplementaryConditions =
            true ∧
          physicalDirac1950SupplementaryReductionReadout.supplementaryConditionsPreserveIntegrability =
              false ∧
            ¬PhysicalDiracSupplementaryReductionAt
              physicalDiracSupplementaryIntegrabilityClaimedControl := by
  refine
    ⟨physical_dirac_supplementary_motion_reduction_is_nonvacuous,
      rfl, rfl, rfl, ?_⟩
  norm_num [PhysicalDiracSupplementaryReductionAt,
    physicalDiracSupplementaryIntegrabilityClaimedControl,
    physicalDirac1950SupplementaryReductionReadout,
    physicalDirac1950IteratedConsistencyReadout]

theorem
    dirac_relativistic_forms_distinguish_instant_point_front_and_infinite_surface_freedoms :
    PhysicalDiracRelativisticFormAt physicalDirac1950InstantFormReadout ∧
      PhysicalDiracRelativisticFormAt physicalDirac1950PointFormReadout ∧
        PhysicalDiracRelativisticFormAt physicalDirac1950FrontFormReadout ∧
          PhysicalDiracRelativisticFormAt
              physicalDirac1950SpacelikeSurfaceReadout ∧
            physicalDirac1950InstantFormReadout.relativisticRequiredFreedomCount =
                4 ∧
              physicalDirac1950PointFormReadout.relativisticRequiredFreedomCount =
                  4 ∧
                physicalDirac1950FrontFormReadout.relativisticRequiredFreedomCount =
                    3 ∧
                  physicalDirac1950SpacelikeSurfaceReadout.infiniteRelativisticFreedomFamily =
                      true ∧
                    physicalDirac1950InstantFormReadout.relativisticForm ≠
                        physicalDirac1950PointFormReadout.relativisticForm ∧
                      ¬PhysicalDiracRelativisticFormAt
                          physicalDiracWrongInstantFreedomCountControl ∧
                        ¬PhysicalDiracRelativisticFormAt
                            physicalDiracPointClaimedInstantFormControl ∧
                          ¬PhysicalDiracRelativisticFormAt
                              physicalDiracWrongFrontFreedomCountControl ∧
                            ¬PhysicalDiracRelativisticFormAt
                              physicalDiracSpacelikeSurfaceClaimedFiniteControl := by
  refine
    ⟨physical_dirac_instant_relativistic_form_is_nonvacuous,
      physical_dirac_point_relativistic_form_is_nonvacuous,
      physical_dirac_front_relativistic_form_is_nonvacuous,
      physical_dirac_general_spacelike_surface_is_nonvacuous,
      rfl, rfl, rfl, rfl, by decide, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalDiracRelativisticFormAt,
      PhysicalCommonConstraintConsistencyAt,
      physicalDiracWrongInstantFreedomCountControl,
      physicalDiracPointClaimedInstantFormControl,
      physicalDiracWrongFrontFreedomCountControl,
      physicalDiracSpacelikeSurfaceClaimedFiniteControl,
      physicalDirac1950SpacelikeSurfaceReadout,
      physicalDirac1950FrontFormReadout,
      physicalDirac1950PointFormReadout,
      physicalDirac1950InstantFormReadout,
      physicalDirac1950IteratedConsistencyReadout]
  all_goals simp

theorem
    dirac_first_class_quantization_keeps_operator_ordering_and_full_consistency_open :
    PhysicalDiracConditionalQuantizationAt
        physicalDirac1950ConditionalQuantizationReadout ∧
      physicalDirac1950ConditionalQuantizationReadout.secondClassRemovedBeforeQuantization =
          true ∧
        physicalDirac1950ConditionalQuantizationReadout.firstClassQuantumStateConditionsAvailable =
            true ∧
          physicalDirac1950ConditionalQuantizationReadout.operatorOrderingResolved =
              false ∧
            physicalDirac1950ConditionalQuantizationReadout.quantumConstraintAlgebraConsistencyProved =
                false ∧
              ¬PhysicalDiracConditionalQuantizationAt
                  physicalDiracOperatorOrderingClaimedResolvedControl ∧
                ¬PhysicalDiracConditionalQuantizationAt
                    physicalDiracSecondClassNotRemovedBeforeQuantizationControl ∧
                  ¬PhysicalDiracConditionalQuantizationAt
                      physicalDiracMultiplierOperatorIntroducedControl ∧
                    ¬PhysicalDiracConditionalQuantizationAt
                      physicalDiracQuantumConsistencyClaimedProvedControl := by
  refine
    ⟨physical_dirac_conditional_quantization_boundary_is_nonvacuous,
      rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalDiracConditionalQuantizationAt,
      PhysicalDiracModifiedBracketCoreAt, PhysicalDiracConsistencyCoreAt,
      PhysicalDiracHamiltonianAt, PhysicalCommonConstraintConsistencyAt,
      physicalDiracOperatorOrderingClaimedResolvedControl,
      physicalDiracSecondClassNotRemovedBeforeQuantizationControl,
      physicalDiracMultiplierOperatorIntroducedControl,
      physicalDiracQuantumConsistencyClaimedProvedControl,
      physicalDirac1950ConditionalQuantizationReadout,
      physicalDirac1950SecondClassBracketReadout,
      physicalDirac1950IteratedConsistencyReadout]

theorem
    anderson_bergmann_descriptor_order_bounds_do_not_fix_exact_constraint_counts :
    PhysicalAndersonBergmannInvariantCompletionAt
        physicalAndersonBergmann1951UnsaturatedDescriptorBoundReadout ∧
      PhysicalAndersonBergmannInvariantCompletionAt
          physicalAndersonBergmann1951ElectromagneticReadout ∧
        physicalAndersonBergmann1951UnsaturatedDescriptorBoundReadout.descriptorCount =
            1 ∧
          physicalAndersonBergmann1951UnsaturatedDescriptorBoundReadout.descriptorConstraintUpperBound =
              2 ∧
            physicalAndersonBergmann1951UnsaturatedDescriptorBoundReadout.completedConstraintCount =
                1 ∧
              physicalAndersonBergmann1951ElectromagneticReadout.completedConstraintCount =
                  2 ∧
                ¬PhysicalAndersonBergmannInvariantCompletionAt
                    physicalAndersonBergmannWrongDescriptorBoundControl ∧
                  ¬PhysicalAndersonBergmannInvariantCompletionAt
                    physicalAndersonBergmannGeneratorClosureWithoutPreservationControl := by
  refine
    ⟨physical_anderson_bergmann_unsaturated_descriptor_bound_is_nonvacuous,
      physical_anderson_bergmann_electromagnetic_generator_is_nonvacuous.1,
      rfl, rfl, rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalAndersonBergmannInvariantCompletionAt,
      PhysicalCommonConstraintConsistencyAt,
      physicalAndersonBergmannWrongDescriptorBoundControl,
      physicalAndersonBergmannGeneratorClosureWithoutPreservationControl,
      physicalAndersonBergmann1951ElectromagneticReadout,
      physicalDirac1950IteratedConsistencyReadout]

theorem
    anderson_bergmann_electromagnetic_generator_needs_primary_derivative_and_secondary_gauss_law :
    PhysicalAndersonBergmannElectromagneticAt
        physicalAndersonBergmann1951ElectromagneticReadout ∧
      physicalAndersonBergmann1951ElectromagneticReadout.primaryConstraintCount =
          1 ∧
        physicalAndersonBergmann1951ElectromagneticReadout.secondaryConstraintCount =
            1 ∧
          physicalAndersonBergmann1951ElectromagneticReadout.electromagneticGeneratorOffSurface =
              21 ∧
            physicalAndersonBergmann1951ElectromagneticReadout.electromagneticGeneratorOnPrimarySurface =
                6 ∧
              physicalAndersonBergmann1951ElectromagneticReadout.electromagneticGeneratorOnCompletedSurface =
                  0 ∧
                physicalAndersonBergmann1951ElectromagneticReadout.electromagneticPrimaryHamiltonianBracket =
                    3 ∧
                  ¬PhysicalAndersonBergmannElectromagneticAt
                      physicalAndersonBergmannMissingDescriptorDerivativeControl ∧
                    ¬PhysicalAndersonBergmannElectromagneticAt
                        physicalAndersonBergmannWrongElectromagneticGeneratorControl ∧
                      ¬PhysicalAndersonBergmannElectromagneticAt
                          physicalAndersonBergmannWrongPrimaryHamiltonianBracketControl ∧
                        ¬PhysicalAndersonBergmannElectromagneticAt
                          physicalAndersonBergmannElectromagneticSecondaryOmittedControl := by
  refine
    ⟨physical_anderson_bergmann_electromagnetic_generator_is_nonvacuous,
      rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalAndersonBergmannElectromagneticAt,
      PhysicalAndersonBergmannInvariantCompletionAt,
      PhysicalCommonConstraintConsistencyAt,
      physicalAndersonBergmannMissingDescriptorDerivativeControl,
      physicalAndersonBergmannWrongElectromagneticGeneratorControl,
      physicalAndersonBergmannWrongPrimaryHamiltonianBracketControl,
      physicalAndersonBergmannElectromagneticSecondaryOmittedControl,
      physicalAndersonBergmann1951ElectromagneticReadout,
      physicalDirac1950IteratedConsistencyReadout]

theorem
    anderson_bergmann_coordinate_generator_retains_eight_constraints_and_off_surface_velocity :
    PhysicalAndersonBergmannCoordinateAt
        physicalAndersonBergmann1951CoordinateReadout ∧
      physicalAndersonBergmann1951CoordinateReadout.primaryConstraintCount =
          4 ∧
        physicalAndersonBergmann1951CoordinateReadout.secondaryConstraintCount =
            4 ∧
          physicalAndersonBergmann1951CoordinateReadout.completedConstraintCount =
              8 ∧
            physicalAndersonBergmann1951CoordinateReadout.coordinateVelocityContributionOffSurface =
                6 ∧
              physicalAndersonBergmann1951CoordinateReadout.coordinateVelocityContributionOnPrimarySurface =
                  0 ∧
                physicalAndersonBergmann1951CoordinateReadout.coordinateGeneratorOffSurface =
                    -14 ∧
                  physicalAndersonBergmann1951CoordinateReadout.coordinateGeneratorOnPrimarySurface =
                      -8 ∧
                    ¬PhysicalAndersonBergmannCoordinateAt
                        physicalAndersonBergmannWrongCoordinateConstraintCountControl ∧
                      ¬PhysicalAndersonBergmannCoordinateAt
                          physicalAndersonBergmannCoordinateVelocityTermErasedControl ∧
                        ¬PhysicalAndersonBergmannCoordinateAt
                            physicalAndersonBergmannCoordinateVelocityTermSurvivesOnSurfaceControl ∧
                          ¬PhysicalAndersonBergmannCoordinateAt
                              physicalAndersonBergmannWrongCoordinateGeneratorControl ∧
                            ¬PhysicalAndersonBergmannCoordinateAt
                              physicalAndersonBergmannWrongCoordinateSecondaryControl := by
  refine
    ⟨physical_anderson_bergmann_coordinate_generator_is_nonvacuous,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalAndersonBergmannCoordinateAt,
      PhysicalAndersonBergmannCoordinateCoreAt,
      PhysicalAndersonBergmannInvariantCompletionAt,
      PhysicalCommonConstraintConsistencyAt,
      physicalAndersonBergmannWrongCoordinateConstraintCountControl,
      physicalAndersonBergmannCoordinateVelocityTermErasedControl,
      physicalAndersonBergmannCoordinateVelocityTermSurvivesOnSurfaceControl,
      physicalAndersonBergmannWrongCoordinateGeneratorControl,
      physicalAndersonBergmannWrongCoordinateSecondaryControl,
      physicalAndersonBergmann1951CoordinateReadout,
      physicalAndersonBergmann1951ElectromagneticReadout,
      physicalDirac1950IteratedConsistencyReadout]

theorem
    anderson_bergmann_fixed_hamiltonian_uniqueness_does_not_resolve_singular_region_quantization :
    PhysicalAndersonBergmannQualifiedInitialValueAt
        physicalAndersonBergmann1951QualifiedInitialValueReadout ∧
      physicalAndersonBergmann1951QualifiedInitialValueReadout.completedConstraintCount =
          8 ∧
        physicalAndersonBergmann1951QualifiedInitialValueReadout.initialSatisfiedConstraintCount =
            8 ∧
          physicalAndersonBergmann1951QualifiedInitialValueReadout.canonicalSolutionCount =
              1 ∧
            physicalAndersonBergmann1951QualifiedInitialValueReadout.coordinateChangeAwayFromInitialSurfaceChangesHamiltonian =
                true ∧
              physicalAndersonBergmann1951QualifiedInitialValueReadout.covariantQuantizationReady =
                  false ∧
                ¬PhysicalAndersonBergmannQualifiedInitialValueAt
                    physicalAndersonBergmannMissingGlobalHamiltonianChoiceControl ∧
                  ¬PhysicalAndersonBergmannQualifiedInitialValueAt
                      physicalAndersonBergmannCoordinateChangeKeepsHamiltonianControl ∧
                    ¬PhysicalAndersonBergmannQualifiedInitialValueAt
                        physicalAndersonBergmannQuantizationClaimedReadyControl ∧
                      ¬PhysicalAndersonBergmannQualifiedInitialValueAt
                        physicalAndersonBergmannSingularRegionClaimedResolvedControl := by
  refine
    ⟨physical_anderson_bergmann_qualified_initial_value_is_nonvacuous,
      rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalAndersonBergmannQualifiedInitialValueAt,
      PhysicalAndersonBergmannCoordinateCoreAt,
      PhysicalAndersonBergmannInvariantCompletionAt,
      PhysicalCommonConstraintConsistencyAt,
      physicalAndersonBergmannMissingGlobalHamiltonianChoiceControl,
      physicalAndersonBergmannCoordinateChangeKeepsHamiltonianControl,
      physicalAndersonBergmannQuantizationClaimedReadyControl,
      physicalAndersonBergmannSingularRegionClaimedResolvedControl,
      physicalAndersonBergmann1951QualifiedInitialValueReadout,
      physicalAndersonBergmann1951CoordinateReadout,
      physicalAndersonBergmann1951ElectromagneticReadout,
      physicalDirac1950IteratedConsistencyReadout]

theorem constraint_consistency_source_overclaims_remain_epistemically_open :
    physicalConstraintInterpretationPossibility.TentativeAt
        physicalConstraintInterpretationEstablishment
          .weakConstraintCanBeInsertedStronglyIntoPoissonBrackets
            .dirac1950GeneralizedHamiltonianDynamics ∧
      physicalConstraintInterpretationPossibility.TentativeAt
          physicalConstraintInterpretationEstablishment
            .primaryConstraintsAutomaticallyRemainPreserved
              .dirac1950GeneralizedHamiltonianDynamics ∧
        physicalConstraintInterpretationPossibility.TentativeAt
            physicalConstraintInterpretationEstablishment
              .firstClassMultiplierCanBeFixedWithoutSupplementaryConditions
                .dirac1950GeneralizedHamiltonianDynamics ∧
          physicalConstraintInterpretationPossibility.TentativeAt
              physicalConstraintInterpretationEstablishment
                .secondClassMultiplierRemainsArbitrary
                  .dirac1950GeneralizedHamiltonianDynamics ∧
            physicalConstraintInterpretationPossibility.TentativeAt
                physicalConstraintInterpretationEstablishment
                  .singularSecondClassMatrixAdmitsDiracReduction
                    .dirac1950GeneralizedHamiltonianDynamics ∧
              physicalConstraintInterpretationPossibility.TentativeAt
                  physicalConstraintInterpretationEstablishment
                    .firstClassGaugeOrbitsAutomaticallyIdentifyPhysicalStates
                      .dirac1950GeneralizedHamiltonianDynamics ∧
                physicalConstraintInterpretationPossibility.TentativeAt
                    physicalConstraintInterpretationEstablishment
                      .equalRelativisticFreedomCountIdentifiesInstantAndPointForms
                        .dirac1950GeneralizedHamiltonianDynamics ∧
                  physicalConstraintInterpretationPossibility.TentativeAt
                      physicalConstraintInterpretationEstablishment
                        .descriptorOrderUpperBoundFixesExactConstraintCount
                          .andersonBergmann1951CovariantFieldConstraints ∧
                    physicalConstraintInterpretationPossibility.TentativeAt
                        physicalConstraintInterpretationEstablishment
                          .electromagneticGaugeGeneratorNeedsNoDescriptorDerivative
                            .andersonBergmann1951CovariantFieldConstraints ∧
                      physicalConstraintInterpretationPossibility.TentativeAt
                          physicalConstraintInterpretationEstablishment
                            .coordinateGaugeGeneratorIsVelocityIndependentOffSurface
                              .andersonBergmann1951CovariantFieldConstraints ∧
                        physicalConstraintInterpretationPossibility.TentativeAt
                            physicalConstraintInterpretationEstablishment
                              .generatorFunctionGroupByItselfPreservesConstraints
                                .andersonBergmann1951CovariantFieldConstraints ∧
                          physicalConstraintInterpretationPossibility.TentativeAt
                              physicalConstraintInterpretationEstablishment
                                .fixedHamiltonianInitialUniquenessForbidsChangedHamiltonians
                                  .andersonBergmann1951CovariantFieldConstraints ∧
                            physicalConstraintInterpretationPossibility.TentativeAt
                                physicalConstraintInterpretationEstablishment
                                  .classicalConstraintCompletionSolvesOperatorOrdering
                                    .dirac1950GeneralizedHamiltonianDynamics ∧
                              physicalConstraintInterpretationPossibility.TentativeAt
                                  physicalConstraintInterpretationEstablishment
                                    .singularRegionCovariantQuantizationHasAlreadyBeenCompleted
                                      .andersonBergmann1951CovariantFieldConstraints := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalConstraintInterpretationPossibility,
    physicalConstraintInterpretationEstablishment]

theorem
    constraint_completion_distinguishes_weak_hamiltonians_multiplier_classes_dirac_brackets_descriptor_generators_and_quantization_scope :
    PhysicalSourceConstraintConsistencyAt
        .dirac1950GeneralizedHamiltonianDynamics
          physicalDirac1950IteratedConsistencyReadout ∧
      PhysicalDiracSecondClassBracketAt
          physicalDirac1950SecondClassBracketReadout ∧
        PhysicalDiracSupplementaryReductionAt
            physicalDirac1950SupplementaryReductionReadout ∧
          PhysicalDiracRelativisticFormAt physicalDirac1950InstantFormReadout ∧
            PhysicalDiracRelativisticFormAt physicalDirac1950PointFormReadout ∧
              PhysicalDiracRelativisticFormAt physicalDirac1950FrontFormReadout ∧
                PhysicalDiracRelativisticFormAt
                    physicalDirac1950SpacelikeSurfaceReadout ∧
                  PhysicalDiracConditionalQuantizationAt
                      physicalDirac1950ConditionalQuantizationReadout ∧
                    PhysicalSourceConstraintConsistencyAt
                        .andersonBergmann1951CovariantFieldConstraints
                          physicalAndersonBergmann1951ElectromagneticReadout ∧
                      PhysicalAndersonBergmannCoordinateAt
                          physicalAndersonBergmann1951CoordinateReadout ∧
                        PhysicalAndersonBergmannQualifiedInitialValueAt
                            physicalAndersonBergmann1951QualifiedInitialValueReadout ∧
                          physicalDirac1950SecondClassBracketReadout.modifiedObservableBracket =
                              4 ∧
                            physicalAndersonBergmann1951ElectromagneticReadout.electromagneticGeneratorOffSurface =
                                21 ∧
                              physicalAndersonBergmann1951CoordinateReadout.coordinateGeneratorOffSurface =
                                  -14 ∧
                                physicalAndersonBergmann1951QualifiedInitialValueReadout.covariantQuantizationReady =
                                  false := by
  exact
    ⟨⟨rfl, Or.inl
        ⟨rfl, Or.inl
          physical_dirac_iterated_constraint_completion_is_nonvacuous⟩⟩,
      physical_dirac_second_class_modified_bracket_is_nonvacuous,
      physical_dirac_supplementary_motion_reduction_is_nonvacuous,
      physical_dirac_instant_relativistic_form_is_nonvacuous,
      physical_dirac_point_relativistic_form_is_nonvacuous,
      physical_dirac_front_relativistic_form_is_nonvacuous,
      physical_dirac_general_spacelike_surface_is_nonvacuous,
      physical_dirac_conditional_quantization_boundary_is_nonvacuous,
      ⟨rfl, Or.inr
        ⟨rfl, Or.inl
          physical_anderson_bergmann_electromagnetic_generator_is_nonvacuous⟩⟩,
      physical_anderson_bergmann_coordinate_generator_is_nonvacuous,
      physical_anderson_bergmann_qualified_initial_value_is_nonvacuous,
      rfl, rfl, rfl, rfl⟩

end Countermodels

end ConstraintConsistencyCompletionContext

end PhysicsLogic.Framework
