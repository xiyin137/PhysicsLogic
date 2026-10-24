import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.Observer
import PhysicsLogic.Philosophy.Measurement
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Linear Relative-State Measurement

Everett 1957, Zeh 1970, and Rovelli 1996 independently use the same narrow
technical route. A measurement interaction is calibrated on two distinct
system alternatives, the input contains their superposition, and linear
evolution produces a final state with two correlated system-observer-record
terms. A separate paper-local interpretation makes each record definite only
relative to its corresponding term and rejects a single globally selected
outcome for that same description.

The proof-free shared model retains all thirteen selected physical objects and
all seven relation families used by this route. Paper adapters must certify
those exact semantics before either route applicability or theory/world
grounding can be used.

Everett's branch measure and typicality argument, Zeh's environmental
decoupling calculation, and Rovelli's information postulates and comparison
analysis remain paper-local. This module does not infer a Born rule,
decoherence, an actual-world branch, a statistical mixture, many worlds, or a
solution of the measurement problem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.Observer
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes

universe uState uSystemState uObserverState uRecord uBranch uInteraction
  uRegime uTheory uWorld uObserverSystem uTargetSystem uDerivation

/--
Proof-free semantics selected from one linear relative-state measurement
argument. No field stores a setup proof, calculation, interpretation, or
conclusion.
-/
structure LinearRelativeStateMeasurementModel
    (State : Type uState)
    (SystemState : Type uSystemState)
    (ObserverState : Type uObserverState)
    (Record : Type uRecord)
    (Branch : Type uBranch)
    (Interaction : Type uInteraction)
    (Regime : Type uRegime) where
  inputState : State
  finalState : State
  firstSystemState : SystemState
  secondSystemState : SystemState
  initialObserverState : ObserverState
  firstObserverState : ObserverState
  secondObserverState : ObserverState
  firstRecord : Record
  secondRecord : Record
  firstBranch : Branch
  secondBranch : Branch
  interaction : Interaction
  regime : Regime
  calibratedOn :
    Interaction → SystemState → ObserverState → ObserverState →
      Record → Branch → Regime → Prop
  inputSuperposes :
    State → SystemState → SystemState → Regime → Prop
  linearEvolutionApplies : Interaction → Regime → Prop
  containsBranch : State → Branch → Regime → Prop
  branchCorrelates :
    State → Branch → SystemState → ObserverState → Record → Regime → Prop
  recordDefiniteRelativeTo :
    Record → ObserverState → Branch → Regime → Prop
  globallySelectsSingleOutcome : State → Regime → Prop

/-- The calibrated-superposition constraint used by the shared route. -/
structure LinearRelativeStateMeasurementConstraint
    (State : Type uState)
    (SystemState : Type uSystemState)
    (ObserverState : Type uObserverState)
    (Interaction : Type uInteraction)
    (Regime : Type uRegime) where
  inputState : State
  firstSystemState : SystemState
  secondSystemState : SystemState
  initialObserverState : ObserverState
  interaction : Interaction
  regime : Regime

/-- The same constraint paired with one typed paper-local derivation. -/
structure LinearRelativeStateMeasurementDerivationConstraint
    (State : Type uState)
    (SystemState : Type uSystemState)
    (ObserverState : Type uObserverState)
    (Interaction : Type uInteraction)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  measurementConstraint :
    LinearRelativeStateMeasurementConstraint
      State SystemState ObserverState Interaction Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/--
The correlated two-record phenomenon produced by the selected measurement.
It retains the situated output without retaining a derivation token.
-/
structure LinearRelativeStateMeasurementPhenomenon
    (State : Type uState)
    (SystemState : Type uSystemState)
    (ObserverState : Type uObserverState)
    (Record : Type uRecord)
    (Branch : Type uBranch)
    (Regime : Type uRegime) where
  finalState : State
  firstSystemState : SystemState
  secondSystemState : SystemState
  firstObserverState : ObserverState
  secondObserverState : ObserverState
  firstRecord : Record
  secondRecord : Record
  firstBranch : Branch
  secondBranch : Branch
  regime : Regime

namespace LinearRelativeStateMeasurementModel

variable
  {State : Type uState}
  {SystemState : Type uSystemState}
  {ObserverState : Type uObserverState}
  {Record : Type uRecord}
  {Branch : Type uBranch}
  {Interaction : Type uInteraction}
  {Regime : Type uRegime}

/--
The complete inhabited two-alternative route, stated directly on every
retained physical index and relation family. This is stronger than a
collection of implication-valued calculations: both calibrations, both
correlated branches, both relative records, and failure of global selection
hold at the same selected measurement.
-/
def NonvacuousLinearRelativeStateMeasurementAt
    (model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime) :
    Prop :=
  model.firstSystemState ≠ model.secondSystemState ∧
    model.firstObserverState ≠ model.secondObserverState ∧
      model.firstRecord ≠ model.secondRecord ∧
        model.firstBranch ≠ model.secondBranch ∧
          model.calibratedOn model.interaction model.firstSystemState
              model.initialObserverState model.firstObserverState
                model.firstRecord model.firstBranch model.regime ∧
            model.calibratedOn model.interaction model.secondSystemState
                model.initialObserverState model.secondObserverState
                  model.secondRecord model.secondBranch model.regime ∧
              model.inputSuperposes model.inputState model.firstSystemState
                  model.secondSystemState model.regime ∧
                model.linearEvolutionApplies model.interaction model.regime ∧
                  model.containsBranch model.finalState model.firstBranch
                      model.regime ∧
                    model.containsBranch model.finalState model.secondBranch
                        model.regime ∧
                      model.branchCorrelates model.finalState model.firstBranch
                          model.firstSystemState model.firstObserverState
                            model.firstRecord model.regime ∧
                        model.branchCorrelates model.finalState model.secondBranch
                            model.secondSystemState model.secondObserverState
                              model.secondRecord model.regime ∧
                          model.recordDefiniteRelativeTo model.firstRecord
                              model.firstObserverState model.firstBranch
                                model.regime ∧
                            model.recordDefiniteRelativeTo model.secondRecord
                                model.secondObserverState model.secondBranch
                                  model.regime ∧
                              ¬model.globallySelectsSingleOutcome
                                model.finalState model.regime

def selectedLinearRelativeStateMeasurementConstraint
    (model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime) :
    LinearRelativeStateMeasurementConstraint
      State SystemState ObserverState Interaction Regime where
  inputState := model.inputState
  firstSystemState := model.firstSystemState
  secondSystemState := model.secondSystemState
  initialObserverState := model.initialObserverState
  interaction := model.interaction
  regime := model.regime

def selectedLinearRelativeStateMeasurementDerivationConstraint
    (model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    LinearRelativeStateMeasurementDerivationConstraint
      State SystemState ObserverState Interaction Regime Derivation where
  measurementConstraint :=
    model.selectedLinearRelativeStateMeasurementConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

def selectedLinearRelativeStateMeasurementPhenomenon
    (model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime) :
    LinearRelativeStateMeasurementPhenomenon
      State SystemState ObserverState Record Branch Regime where
  finalState := model.finalState
  firstSystemState := model.firstSystemState
  secondSystemState := model.secondSystemState
  firstObserverState := model.firstObserverState
  secondObserverState := model.secondObserverState
  firstRecord := model.firstRecord
  secondRecord := model.secondRecord
  firstBranch := model.firstBranch
  secondBranch := model.secondBranch
  regime := model.regime

/--
One directly realized branch of a relative-state measurement. Calibration,
presence in the final state, system-observer-record correlation, and relative
record definiteness remain separate propositions on the selected model.
-/
def RelativeRecordBranchAt
    (model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime)
    (systemState : SystemState) (observerState : ObserverState)
    (record : Record) (branch : Branch) : Prop :=
  model.calibratedOn model.interaction systemState
      model.initialObserverState observerState record branch model.regime ∧
    model.containsBranch model.finalState branch model.regime ∧
      model.branchCorrelates model.finalState branch systemState
          observerState record model.regime ∧
        model.recordDefiniteRelativeTo record observerState branch model.regime

def FirstRelativeRecordBranchAt
    (model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime) :
    Prop :=
  model.RelativeRecordBranchAt model.firstSystemState
    model.firstObserverState model.firstRecord model.firstBranch

def SecondRelativeRecordBranchAt
    (model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime) :
    Prop :=
  model.RelativeRecordBranchAt model.secondSystemState
    model.secondObserverState model.secondRecord model.secondBranch

/--
Paper-local bridges from one realized technical branch to the four independent
conditions defining an operational observer. The observer and target systems
are external to the calculation model: neither is inferred from the names of
`ObserverState` or `SystemState`.
-/
def OperationalObserverBridgeAt
    {ObserverSystem : Type uObserverSystem}
    {TargetSystem : Type uTargetSystem}
    (model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime)
    (observerContext :
      OperationalObserverContext
        ObserverSystem TargetSystem Interaction Record Regime)
    (observer : ObserverSystem) (target : TargetSystem)
    (systemState : SystemState) (observerState : ObserverState)
    (record : Record) (branch : Branch) : Prop :=
  observerContext.physicalSystemAt observer model.regime ∧
    (model.calibratedOn model.interaction systemState
        model.initialObserverState observerState record branch model.regime →
      observerContext.interactsWithAt
        model.interaction observer target model.regime) ∧
      (model.branchCorrelates model.finalState branch systemState
          observerState record model.regime →
        observerContext.informationProducedByAt
          model.interaction record model.regime) ∧
        (model.recordDefiniteRelativeTo
            record observerState branch model.regime →
          observerContext.informationAvailableToAboutAt
            record observer target model.regime)

/-- A realized relative record becomes an observer role only through bridges. -/
theorem relative_record_branch_and_bridge_realize_operational_observer
    {ObserverSystem : Type uObserverSystem}
    {TargetSystem : Type uTargetSystem}
    (model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime)
    (observerContext :
      OperationalObserverContext
        ObserverSystem TargetSystem Interaction Record Regime)
    (observer : ObserverSystem) (target : TargetSystem)
    (systemState : SystemState) (observerState : ObserverState)
    (record : Record) (branch : Branch)
    (relativeBranch :
      model.RelativeRecordBranchAt
        systemState observerState record branch)
    (bridge :
      model.OperationalObserverBridgeAt observerContext observer target
        systemState observerState record branch) :
    observerContext.OperationalObserverOfAt
      observer target model.interaction record model.regime :=
  physical_interaction_with_recorded_information_yields_operational_observer
    observerContext observer target model.interaction record model.regime
      bridge.1 (bridge.2.1 relativeBranch.1)
        (bridge.2.2.1 relativeBranch.2.2.1)
          (bridge.2.2.2 relativeBranch.2.2.2)

end LinearRelativeStateMeasurementModel

structure LinearRelativeStateMeasurementTheory
    (Theory : Type uTheory)
    (State : Type uState)
    (SystemState : Type uSystemState)
    (ObserverState : Type uObserverState)
    (Record : Type uRecord)
    (Branch : Type uBranch)
    (Interaction : Type uInteraction)
    (Regime : Type uRegime) where
  theory : Theory
  model :
    LinearRelativeStateMeasurementModel
      State SystemState ObserverState Record Branch Interaction Regime

structure LinearRelativeStateMeasurementWorld
    (World : Type uWorld)
    (State : Type uState)
    (SystemState : Type uSystemState)
    (ObserverState : Type uObserverState)
    (Record : Type uRecord)
    (Branch : Type uBranch)
    (Interaction : Type uInteraction)
    (Regime : Type uRegime) where
  world : World
  model :
    LinearRelativeStateMeasurementModel
      State SystemState ObserverState Record Branch Interaction Regime

inductive LinearRelativeStateMeasurementClaim where
  | selectedLinearRelativeStateMeasurementSemantics
  | selectedAlternativesDistinct
  | firstCalibration
  | secondCalibration
  | inputSuperposition
  | linearEvolution
  | calibratedSuperpositionSetup
  | linearCorrelationCalculation
  | firstBranchPresent
  | secondBranchPresent
  | firstBranchCorrelated
  | secondBranchCorrelated
  | relativeRecordInterpretation
  | firstRelativeRecordDefinite
  | secondRelativeRecordDefinite
  | noGlobalSingleOutcome
  | routeApplicable
  | establishedRelativeStateMeasurement
deriving DecidableEq, Repr

structure LinearRelativeStateMeasurementInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (State : Type uState)
    (SystemState : Type uSystemState)
    (ObserverState : Type uObserverState)
    (Record : Type uRecord)
    (Branch : Type uBranch)
    (Interaction : Type uInteraction)
    (Regime : Type uRegime) where
  theoryUsesMeasurementModel :
    Theory →
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime →
        Prop
  measurementModelRepresentsWorld :
    LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime →
      World → Prop
  theoryClaim :
    Theory →
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime →
      LinearRelativeStateMeasurementClaim → Prop
  physicalClaim :
    World →
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime →
      LinearRelativeStateMeasurementClaim → Prop

/--
Shared relational semantics for the repeated linear-correlation and
relative-record route. The physical meanings of states, records, branches,
and interactions remain paper-local.
-/
structure LinearRelativeStateMeasurementContext
    (State : Type uState)
    (SystemState : Type uSystemState)
    (ObserverState : Type uObserverState)
    (Record : Type uRecord)
    (Branch : Type uBranch)
    (Interaction : Type uInteraction)
    (Regime : Type uRegime) where
  selectedInputState : State
  selectedFinalState : State
  selectedFirstSystemState : SystemState
  selectedSecondSystemState : SystemState
  selectedInitialObserverState : ObserverState
  selectedFirstObserverState : ObserverState
  selectedSecondObserverState : ObserverState
  selectedFirstRecord : Record
  selectedSecondRecord : Record
  selectedFirstBranch : Branch
  selectedSecondBranch : Branch
  selectedInteraction : Interaction
  selectedRegime : Regime
  calibratedOn :
    Interaction → SystemState → ObserverState → ObserverState →
      Record → Branch → Regime → Prop
  inputSuperposes :
    State → SystemState → SystemState → Regime → Prop
  linearEvolutionApplies : Interaction → Regime → Prop
  containsBranch : State → Branch → Regime → Prop
  branchCorrelates :
    State → Branch → SystemState → ObserverState → Record → Regime → Prop
  recordDefiniteRelativeTo :
    Record → ObserverState → Branch → Regime → Prop
  globallySelectsSingleOutcome : State → Regime → Prop

namespace LinearRelativeStateMeasurementContext

variable
  {State : Type uState}
  {SystemState : Type uSystemState}
  {ObserverState : Type uObserverState}
  {Record : Type uRecord}
  {Branch : Type uBranch}
  {Interaction : Type uInteraction}
  {Regime : Type uRegime}
  (context :
    LinearRelativeStateMeasurementContext
      State SystemState ObserverState Record Branch Interaction Regime)

/-- The exact proof-free calculation model selected by this context. -/
def calculationModelAt
    (inputState finalState : State)
    (firstSystemState secondSystemState : SystemState)
    (initialObserverState firstObserverState secondObserverState :
      ObserverState)
    (firstRecord secondRecord : Record)
    (firstBranch secondBranch : Branch)
    (interaction : Interaction)
    (regime : Regime) :
    LinearRelativeStateMeasurementModel
      State SystemState ObserverState Record Branch Interaction Regime where
  inputState := inputState
  finalState := finalState
  firstSystemState := firstSystemState
  secondSystemState := secondSystemState
  initialObserverState := initialObserverState
  firstObserverState := firstObserverState
  secondObserverState := secondObserverState
  firstRecord := firstRecord
  secondRecord := secondRecord
  firstBranch := firstBranch
  secondBranch := secondBranch
  interaction := interaction
  regime := regime
  calibratedOn := context.calibratedOn
  inputSuperposes := context.inputSuperposes
  linearEvolutionApplies := context.linearEvolutionApplies
  containsBranch := context.containsBranch
  branchCorrelates := context.branchCorrelates
  recordDefiniteRelativeTo := context.recordDefiniteRelativeTo
  globallySelectsSingleOutcome := context.globallySelectsSingleOutcome

/-- Compatibility name for the context-selected calculation model. -/
def modelAt
    (inputState finalState : State)
    (firstSystemState secondSystemState : SystemState)
    (initialObserverState firstObserverState secondObserverState :
      ObserverState)
    (firstRecord secondRecord : Record)
    (firstBranch secondBranch : Branch)
    (interaction : Interaction)
    (regime : Regime) :
    LinearRelativeStateMeasurementModel
      State SystemState ObserverState Record Branch Interaction Regime :=
  context.calculationModelAt inputState finalState firstSystemState
    secondSystemState initialObserverState firstObserverState
      secondObserverState firstRecord secondRecord firstBranch secondBranch
        interaction regime

/-- The unique model fixed by the context's thirteen selected indices. -/
def selectedModel :
    LinearRelativeStateMeasurementModel
      State SystemState ObserverState Record Branch Interaction Regime :=
  context.calculationModelAt context.selectedInputState
    context.selectedFinalState context.selectedFirstSystemState
      context.selectedSecondSystemState context.selectedInitialObserverState
        context.selectedFirstObserverState context.selectedSecondObserverState
          context.selectedFirstRecord context.selectedSecondRecord
            context.selectedFirstBranch context.selectedSecondBranch
              context.selectedInteraction context.selectedRegime

/--
The selected model retains all thirteen physical indices and all seven
semantic relation families exactly. This certificate supplies no setup,
calculation, interpretation, or physical conclusion.
-/
def SelectedLinearRelativeStateMeasurementSemanticsAt
    (model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime) :
    Prop :=
  model = context.selectedModel

def SelectedAlternativesDistinctAt
    (model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime) :
    Prop :=
  model.firstSystemState ≠ model.secondSystemState ∧
    model.firstObserverState ≠ model.secondObserverState ∧
      model.firstRecord ≠ model.secondRecord ∧
        model.firstBranch ≠ model.secondBranch

def CalibratedSuperpositionSetupAt
    (model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime) :
    Prop :=
  context.SelectedLinearRelativeStateMeasurementSemanticsAt model ∧
    SelectedAlternativesDistinctAt model ∧
      model.calibratedOn model.interaction model.firstSystemState
          model.initialObserverState model.firstObserverState
            model.firstRecord model.firstBranch model.regime ∧
        model.calibratedOn model.interaction model.secondSystemState
            model.initialObserverState model.secondObserverState
              model.secondRecord model.secondBranch model.regime ∧
          model.inputSuperposes model.inputState model.firstSystemState
              model.secondSystemState model.regime ∧
            model.linearEvolutionApplies model.interaction model.regime

def LinearCorrelationCalculationAt
    (model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime) :
    Prop :=
  context.CalibratedSuperpositionSetupAt model →
    model.containsBranch model.finalState model.firstBranch model.regime ∧
      model.containsBranch model.finalState model.secondBranch model.regime ∧
        model.branchCorrelates model.finalState model.firstBranch
            model.firstSystemState model.firstObserverState model.firstRecord
              model.regime ∧
          model.branchCorrelates model.finalState model.secondBranch
            model.secondSystemState model.secondObserverState
              model.secondRecord model.regime

def RelativeRecordInterpretationAt
    (model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime) :
    Prop :=
  context.CalibratedSuperpositionSetupAt model →
    model.branchCorrelates model.finalState model.firstBranch
        model.firstSystemState model.firstObserverState model.firstRecord
          model.regime →
      model.branchCorrelates model.finalState model.secondBranch
          model.secondSystemState model.secondObserverState model.secondRecord
            model.regime →
        model.recordDefiniteRelativeTo model.firstRecord
            model.firstObserverState model.firstBranch model.regime ∧
          model.recordDefiniteRelativeTo model.secondRecord
              model.secondObserverState model.secondBranch model.regime ∧
            ¬model.globallySelectsSingleOutcome
              model.finalState model.regime

def LinearRelativeStateMeasurementRouteApplicableAt
    (model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime) :
    Prop :=
  context.CalibratedSuperpositionSetupAt model ∧
    context.LinearCorrelationCalculationAt model ∧
      context.RelativeRecordInterpretationAt model

def EstablishedLinearRelativeStateMeasurementAt
    (model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime) :
    Prop :=
  context.SelectedLinearRelativeStateMeasurementSemanticsAt model ∧
    model.NonvacuousLinearRelativeStateMeasurementAt

def toStructuralExplanationContext
    (model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime) :
    StructuralExplanationContext
      (LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime)
      (LinearRelativeStateMeasurementConstraint
        State SystemState ObserverState Interaction Regime)
      (LinearRelativeStateMeasurementPhenomenon
        State SystemState ObserverState Record Branch Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedLinearRelativeStateMeasurementConstraint ∧
        regime = model.regime ∧
          context.LinearRelativeStateMeasurementRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedLinearRelativeStateMeasurementPhenomenon ∧
        regime = model.regime ∧
          candidate.NonvacuousLinearRelativeStateMeasurementAt

def DirectStructuralLinearRelativeStateMeasurementExplanationAt
    (model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime) :
    Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedLinearRelativeStateMeasurementPhenomenon model.regime

def toSourceSensitiveStructuralExplanationContext
    (model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime)
      (LinearRelativeStateMeasurementDerivationConstraint
        State SystemState ObserverState Interaction Regime Derivation)
      (LinearRelativeStateMeasurementPhenomenon
        State SystemState ObserverState Record Branch Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedLinearRelativeStateMeasurementDerivationConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            context.LinearRelativeStateMeasurementRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedLinearRelativeStateMeasurementPhenomenon ∧
        regime = model.regime ∧
          candidate.NonvacuousLinearRelativeStateMeasurementAt

def DirectSourceStructuralLinearRelativeStateMeasurementExplanationAt
    (model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
    model sourceDerivation derivationObtains).StructurallyExplains
      model model.selectedLinearRelativeStateMeasurementPhenomenon model.regime

theorem established_measurement_iff_selected_nonvacuous
    {model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime} :
    context.EstablishedLinearRelativeStateMeasurementAt model ↔
      context.SelectedLinearRelativeStateMeasurementSemanticsAt model ∧
        model.NonvacuousLinearRelativeStateMeasurementAt :=
  Iff.rfl

def LinearRelativeStateMeasurementClaimHoldsAt
    (model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime) :
    LinearRelativeStateMeasurementClaim → Prop
  | .selectedLinearRelativeStateMeasurementSemantics =>
      context.SelectedLinearRelativeStateMeasurementSemanticsAt model
  | .selectedAlternativesDistinct =>
      SelectedAlternativesDistinctAt model
  | .firstCalibration =>
      model.calibratedOn model.interaction model.firstSystemState
        model.initialObserverState model.firstObserverState model.firstRecord
          model.firstBranch model.regime
  | .secondCalibration =>
      model.calibratedOn model.interaction model.secondSystemState
        model.initialObserverState model.secondObserverState model.secondRecord
          model.secondBranch model.regime
  | .inputSuperposition =>
      model.inputSuperposes model.inputState model.firstSystemState
        model.secondSystemState model.regime
  | .linearEvolution =>
      model.linearEvolutionApplies model.interaction model.regime
  | .calibratedSuperpositionSetup =>
      context.CalibratedSuperpositionSetupAt model
  | .linearCorrelationCalculation =>
      context.LinearCorrelationCalculationAt model
  | .firstBranchPresent =>
      model.containsBranch model.finalState model.firstBranch model.regime
  | .secondBranchPresent =>
      model.containsBranch model.finalState model.secondBranch model.regime
  | .firstBranchCorrelated =>
      model.branchCorrelates model.finalState model.firstBranch
        model.firstSystemState model.firstObserverState model.firstRecord
          model.regime
  | .secondBranchCorrelated =>
      model.branchCorrelates model.finalState model.secondBranch
        model.secondSystemState model.secondObserverState model.secondRecord
          model.regime
  | .relativeRecordInterpretation =>
      context.RelativeRecordInterpretationAt model
  | .firstRelativeRecordDefinite =>
      model.recordDefiniteRelativeTo model.firstRecord
        model.firstObserverState model.firstBranch model.regime
  | .secondRelativeRecordDefinite =>
      model.recordDefiniteRelativeTo model.secondRecord
        model.secondObserverState model.secondBranch model.regime
  | .noGlobalSingleOutcome =>
      ¬model.globallySelectsSingleOutcome model.finalState model.regime
  | .routeApplicable =>
      context.LinearRelativeStateMeasurementRouteApplicableAt model
  | .establishedRelativeStateMeasurement =>
      context.EstablishedLinearRelativeStateMeasurementAt model

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      LinearRelativeStateMeasurementInterpretation
        Theory World State SystemState ObserverState Record Branch Interaction
          Regime) :
    TheoryModelContext
      (LinearRelativeStateMeasurementWorld
        World State SystemState ObserverState Record Branch Interaction Regime)
      (LinearRelativeStateMeasurementTheory
        Theory State SystemState ObserverState Record Branch Interaction
          Regime)
      (LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime)
      LinearRelativeStateMeasurementClaim Unit where
  modelOf model theory :=
    model = theory.model ∧
      context.CalibratedSuperpositionSetupAt model ∧
        interpretation.theoryUsesMeasurementModel theory.theory model
  represents model world _scope :=
    model = world.model ∧
      context.CalibratedSuperpositionSetupAt model ∧
        interpretation.measurementModelRepresentsWorld model world.world
  modelEntails model claim _scope :=
    context.SelectedLinearRelativeStateMeasurementSemanticsAt model ∧
      context.LinearRelativeStateMeasurementClaimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesMeasurementModel theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.measurementModelRepresentsWorld world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def measurementTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime) :
    LinearRelativeStateMeasurementTheory
      Theory State SystemState ObserverState Record Branch Interaction
        Regime :=
  ⟨theory, model⟩

def measurementWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime) :
    LinearRelativeStateMeasurementWorld
      World State SystemState ObserverState Record Branch Interaction
        Regime :=
  ⟨world, model⟩

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      LinearRelativeStateMeasurementInterpretation
        Theory World State SystemState ObserverState Record Branch Interaction
          Regime)
    (theory : Theory)
    (world : World)
    (model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime) :
    Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (measurementTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (measurementWorldAt world model) ()

/--
Ground the exact calibrated-superposition setup using only theory use, world
representation, and conditional claim transfer. No correlation calculation,
relative-record interpretation, branch output, route, or result is assumed.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      LinearRelativeStateMeasurementInterpretation
        Theory World State SystemState ObserverState Record Branch Interaction
          Regime)
    {theory : Theory}
    {world : World}
    {model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime}
    (selectedSetup :
      context.CalibratedSuperpositionSetupAt model)
    (theoryUse :
      interpretation.theoryUsesMeasurementModel theory model)
    (worldRepresentation :
      interpretation.measurementModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.LinearRelativeStateMeasurementClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      ∀ claim,
        context.LinearRelativeStateMeasurementClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (measurementTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (measurementWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, worldTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_calibrated_superposition_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      LinearRelativeStateMeasurementInterpretation
        Theory World State SystemState ObserverState Record Branch Interaction
          Regime)
    {theory : Theory}
    {world : World}
    {model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.CalibratedSuperpositionSetupAt model :=
  grounding.1.1.2.1

def TheoryModelGroundedLinearRelativeStateMeasurementAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      LinearRelativeStateMeasurementInterpretation
        Theory World State SystemState ObserverState Record Branch Interaction
          Regime)
    (theory : Theory)
    (world : World)
    (model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime) :
    Prop :=
  context.EstablishedLinearRelativeStateMeasurementAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_calculation_and_interpretation_make_relative_measurement_applicable
    {model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime}
    (setup : context.CalibratedSuperpositionSetupAt model)
    (calculation : context.LinearCorrelationCalculationAt model)
    (interpretation : context.RelativeRecordInterpretationAt model) :
    context.LinearRelativeStateMeasurementRouteApplicableAt model :=
  ⟨setup, calculation, interpretation⟩

theorem applicable_route_establishes_linear_relative_state_measurement
    {model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime}
    (applicable :
      context.LinearRelativeStateMeasurementRouteApplicableAt model) :
    context.EstablishedLinearRelativeStateMeasurementAt model := by
  rcases applicable with ⟨setup, calculation, interpretation⟩
  rcases setup with
    ⟨selected,
      ⟨systemsDistinct, observersDistinct, recordsDistinct,
        branchesDistinct⟩,
      firstCalibration, secondCalibration, superposition, linearity⟩
  have selectedSetup : context.CalibratedSuperpositionSetupAt model :=
    ⟨selected,
      ⟨systemsDistinct, observersDistinct, recordsDistinct,
        branchesDistinct⟩,
      firstCalibration, secondCalibration, superposition, linearity⟩
  rcases calculation selectedSetup with
    ⟨firstContained, secondContained, firstCorrelation, secondCorrelation⟩
  rcases interpretation selectedSetup firstCorrelation secondCorrelation with
    ⟨firstDefinite, secondDefinite, noGlobalSelection⟩
  exact
    ⟨selected, systemsDistinct, observersDistinct, recordsDistinct,
      branchesDistinct, firstCalibration, secondCalibration, superposition,
      linearity, firstContained, secondContained, firstCorrelation,
      secondCorrelation, firstDefinite, secondDefinite, noGlobalSelection⟩

theorem applicable_route_exhibits_linear_relative_state_measurement_phenomenon
    {model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime}
    (applicable :
      context.LinearRelativeStateMeasurementRouteApplicableAt model) :
    model.NonvacuousLinearRelativeStateMeasurementAt :=
  (context.applicable_route_establishes_linear_relative_state_measurement
    applicable).2

theorem applicable_route_realizes_structural_linear_relative_state_measurement_explanation
    {model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime}
    (applicable :
      context.LinearRelativeStateMeasurementRouteApplicableAt model) :
    context.DirectStructuralLinearRelativeStateMeasurementExplanationAt
      model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedLinearRelativeStateMeasurementConstraint
        model.selectedLinearRelativeStateMeasurementPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with ⟨rfl, _constraint, _regime, route⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_linear_relative_state_measurement_phenomenon
            route⟩

theorem source_derivation_and_applicable_route_realize_source_structural_linear_relative_state_measurement_explanation
    {model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable :
      context.LinearRelativeStateMeasurementRouteApplicableAt model) :
    context.DirectSourceStructuralLinearRelativeStateMeasurementExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedLinearRelativeStateMeasurementDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedLinearRelativeStateMeasurementPhenomenon model.regime
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _regime, _source, route⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_linear_relative_state_measurement_phenomenon
            route⟩

theorem source_structural_linear_relative_state_measurement_explanation_exposes_derivation
    {model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralLinearRelativeStateMeasurementExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

theorem source_structural_linear_relative_state_measurement_explanation_entails_ordinary_explanation
    {model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralLinearRelativeStateMeasurementExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralLinearRelativeStateMeasurementExplanationAt
      model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_linear_relative_state_measurement_explanation
        satisfied.2.2.2.2

/--
An established measurement exposes one inhabited two-alternative route in
which every selected datum and relation is used directly. This theorem does
not add a collapse, probability, decoherence, or observer-independent branch
selection claim.
-/
theorem established_measurement_exhibits_nonvacuous_two_branch_route
    {model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime}
    (established :
      context.EstablishedLinearRelativeStateMeasurementAt model) :
    model.NonvacuousLinearRelativeStateMeasurementAt :=
  established.2

theorem established_measurement_exposes_selected_semantics
    {model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime}
    (established :
      context.EstablishedLinearRelativeStateMeasurementAt model) :
    context.SelectedLinearRelativeStateMeasurementSemanticsAt model :=
  established.1

theorem established_measurement_exposes_calibrated_setup
    {model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime}
    (established :
      context.EstablishedLinearRelativeStateMeasurementAt model) :
    context.CalibratedSuperpositionSetupAt model := by
  rcases established.2 with
    ⟨systemsDistinct, observersDistinct, recordsDistinct, branchesDistinct,
      firstCalibration, secondCalibration, superposition, linearity,
      _firstContained, _secondContained, _firstCorrelation,
      _secondCorrelation, _firstDefinite, _secondDefinite,
      _noGlobalSelection⟩
  exact
    ⟨established.1,
      ⟨systemsDistinct, observersDistinct, recordsDistinct,
        branchesDistinct⟩,
      firstCalibration, secondCalibration, superposition, linearity⟩

theorem established_measurement_exposes_linear_correlation_calculation
    {model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime}
    (established :
      context.EstablishedLinearRelativeStateMeasurementAt model) :
    context.LinearCorrelationCalculationAt model := by
  rcases established.2 with
    ⟨_systemsDistinct, _observersDistinct, _recordsDistinct,
      _branchesDistinct, _firstCalibration, _secondCalibration,
      _superposition, _linearity, firstContained, secondContained,
      firstCorrelation, secondCorrelation, _firstDefinite, _secondDefinite,
      _noGlobalSelection⟩
  intro _setup
  exact
    ⟨firstContained, secondContained, firstCorrelation, secondCorrelation⟩

theorem established_measurement_exposes_relative_record_interpretation
    {model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime}
    (established :
      context.EstablishedLinearRelativeStateMeasurementAt model) :
    context.RelativeRecordInterpretationAt model := by
  rcases established.2 with
    ⟨_systemsDistinct, _observersDistinct, _recordsDistinct,
      _branchesDistinct, _firstCalibration, _secondCalibration,
      _superposition, _linearity, _firstContained, _secondContained,
      _firstCorrelation, _secondCorrelation, firstDefinite, secondDefinite,
      noGlobalSelection⟩
  intro _setup _firstCorrelation _secondCorrelation
  exact ⟨firstDefinite, secondDefinite, noGlobalSelection⟩

theorem established_measurement_exposes_complete_route
    {model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime}
    (established :
      context.EstablishedLinearRelativeStateMeasurementAt model) :
    context.LinearRelativeStateMeasurementRouteApplicableAt model :=
  ⟨context.established_measurement_exposes_calibrated_setup established,
    context.established_measurement_exposes_linear_correlation_calculation
      established,
    context.established_measurement_exposes_relative_record_interpretation
      established⟩

theorem established_measurement_exposes_branch_relative_records
    {model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime}
    (established :
      context.EstablishedLinearRelativeStateMeasurementAt model) :
    model.recordDefiniteRelativeTo model.firstRecord
        model.firstObserverState model.firstBranch model.regime ∧
      model.recordDefiniteRelativeTo model.secondRecord
          model.secondObserverState model.secondBranch model.regime ∧
        ¬model.globallySelectsSingleOutcome model.finalState model.regime := by
  rcases established.2 with
    ⟨_systemsDistinct, _observersDistinct, _recordsDistinct,
      _branchesDistinct, _firstCalibration, _secondCalibration,
      _superposition, _linearity, _firstContained, _secondContained,
      _firstCorrelation, _secondCorrelation, firstDefinite, secondDefinite,
      noGlobalSelection⟩
  exact ⟨firstDefinite, secondDefinite, noGlobalSelection⟩

/-- The established result exposes both complete calibrated record branches. -/
theorem established_measurement_exposes_both_relative_record_branches
    {model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime}
    (established :
      context.EstablishedLinearRelativeStateMeasurementAt model) :
    model.FirstRelativeRecordBranchAt ∧
      model.SecondRelativeRecordBranchAt := by
  rcases established.2 with
    ⟨_systemsDistinct, _observersDistinct, _recordsDistinct,
      _branchesDistinct, firstCalibration, secondCalibration,
      _superposition, _linearity, firstContained, secondContained,
      firstCorrelation, secondCorrelation, firstDefinite, secondDefinite,
      _noGlobalSelection⟩
  exact
    ⟨⟨firstCalibration, firstContained, firstCorrelation, firstDefinite⟩,
      ⟨secondCalibration, secondContained, secondCorrelation,
        secondDefinite⟩⟩

/--
The first calibrated relative record realizes an operational-observer role
only when a paper-local bridge supplies the corresponding physical and
informational interpretation.
-/
theorem established_measurement_and_first_observer_bridge_realize_operational_observer
    {ObserverSystem : Type uObserverSystem}
    {TargetSystem : Type uTargetSystem}
    (observerContext :
      OperationalObserverContext
        ObserverSystem TargetSystem Interaction Record Regime)
    {model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime}
    {observer : ObserverSystem} {target : TargetSystem}
    (established :
      context.EstablishedLinearRelativeStateMeasurementAt model)
    (bridge :
      model.OperationalObserverBridgeAt observerContext observer target
        model.firstSystemState model.firstObserverState
          model.firstRecord model.firstBranch) :
    observerContext.OperationalObserverOfAt
      observer target model.interaction model.firstRecord model.regime :=
  model.relative_record_branch_and_bridge_realize_operational_observer
    observerContext observer target model.firstSystemState
      model.firstObserverState model.firstRecord model.firstBranch
        (context
          |>.established_measurement_exposes_both_relative_record_branches
            established).1 bridge

/-- The symmetric result for the second calibrated relative record. -/
theorem established_measurement_and_second_observer_bridge_realize_operational_observer
    {ObserverSystem : Type uObserverSystem}
    {TargetSystem : Type uTargetSystem}
    (observerContext :
      OperationalObserverContext
        ObserverSystem TargetSystem Interaction Record Regime)
    {model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime}
    {observer : ObserverSystem} {target : TargetSystem}
    (established :
      context.EstablishedLinearRelativeStateMeasurementAt model)
    (bridge :
      model.OperationalObserverBridgeAt observerContext observer target
        model.secondSystemState model.secondObserverState
          model.secondRecord model.secondBranch) :
    observerContext.OperationalObserverOfAt
      observer target model.interaction model.secondRecord model.regime :=
  model.relative_record_branch_and_bridge_realize_operational_observer
    observerContext observer target model.secondSystemState
      model.secondObserverState model.secondRecord model.secondBranch
        (context
          |>.established_measurement_exposes_both_relative_record_branches
            established).2 bridge

theorem established_measurement_realizes_every_shared_claim
    {model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime}
    (established :
      context.EstablishedLinearRelativeStateMeasurementAt model) :
    ∀ claim,
      context.LinearRelativeStateMeasurementClaimHoldsAt model claim := by
  intro claim
  have setup :=
    context.established_measurement_exposes_calibrated_setup established
  have calculation :=
    context.established_measurement_exposes_linear_correlation_calculation
      established
  have interpretation :=
    context.established_measurement_exposes_relative_record_interpretation
      established
  have route :=
    context.established_measurement_exposes_complete_route established
  have nonvacuous := established.2
  rcases nonvacuous with
    ⟨systemsDistinct, observersDistinct, recordsDistinct, branchesDistinct,
      firstCalibration, secondCalibration, superposition, linearity,
      firstContained, secondContained, firstCorrelation, secondCorrelation,
      firstDefinite, secondDefinite, noGlobalSelection⟩
  cases claim with
  | selectedLinearRelativeStateMeasurementSemantics =>
      exact established.1
  | selectedAlternativesDistinct =>
      exact
        ⟨systemsDistinct, observersDistinct, recordsDistinct,
          branchesDistinct⟩
  | firstCalibration => exact firstCalibration
  | secondCalibration => exact secondCalibration
  | inputSuperposition => exact superposition
  | linearEvolution => exact linearity
  | calibratedSuperpositionSetup => exact setup
  | linearCorrelationCalculation => exact calculation
  | firstBranchPresent => exact firstContained
  | secondBranchPresent => exact secondContained
  | firstBranchCorrelated => exact firstCorrelation
  | secondBranchCorrelated => exact secondCorrelation
  | relativeRecordInterpretation => exact interpretation
  | firstRelativeRecordDefinite => exact firstDefinite
  | secondRelativeRecordDefinite => exact secondDefinite
  | noGlobalSingleOutcome => exact noGlobalSelection
  | routeApplicable => exact route
  | establishedRelativeStateMeasurement => exact established

theorem established_measurement_and_grounding_establish_grounded_measurement
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      LinearRelativeStateMeasurementInterpretation
        Theory World State SystemState ObserverState Record Branch Interaction
          Regime}
    {theory : Theory}
    {world : World}
    {model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime}
    (established :
      context.EstablishedLinearRelativeStateMeasurementAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedLinearRelativeStateMeasurementAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_measurement_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      LinearRelativeStateMeasurementInterpretation
        Theory World State SystemState ObserverState Record Branch Interaction
          Regime}
    {theory : Theory}
    {world : World}
    {model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime}
    (grounded :
      context.TheoryModelGroundedLinearRelativeStateMeasurementAt
        interpretation theory world model) :
    context.LinearRelativeStateMeasurementRouteApplicableAt model :=
  context.established_measurement_exposes_complete_route grounded.1

theorem grounded_measurement_exposes_calibrated_superposition_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      LinearRelativeStateMeasurementInterpretation
        Theory World State SystemState ObserverState Record Branch Interaction
          Regime}
    {theory : Theory}
    {world : World}
    {model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime}
    (grounded :
      context.TheoryModelGroundedLinearRelativeStateMeasurementAt
        interpretation theory world model) :
    context.CalibratedSuperpositionSetupAt model :=
  context.theory_model_grounding_exposes_calibrated_superposition_setup
    interpretation grounded.2

theorem grounded_measurement_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      LinearRelativeStateMeasurementInterpretation
        Theory World State SystemState ObserverState Record Branch Interaction
          Regime}
    {theory : Theory}
    {world : World}
    {model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime}
    (grounded :
      context.TheoryModelGroundedLinearRelativeStateMeasurementAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_measurement_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      LinearRelativeStateMeasurementInterpretation
        Theory World State SystemState ObserverState Record Branch Interaction
          Regime}
    {theory : Theory}
    {world : World}
    {model :
      LinearRelativeStateMeasurementModel
        State SystemState ObserverState Record Branch Interaction Regime}
    (grounded :
      context.TheoryModelGroundedLinearRelativeStateMeasurementAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (measurementTheoryAt theory model) claim ()) ∧
        (context.toTheoryModelContext interpretation
          |>.trueIn
            (measurementWorldAt world model) claim ()) := by
  intro claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1,
      context.established_measurement_realizes_every_shared_claim
        grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (measurementTheoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (measurementWorldAt world model)
        claim () modelConclusion grounded.2.2⟩

namespace Countermodels

def relativeWithoutGlobalSelection :
    LinearRelativeStateMeasurementContext
      Bool Bool Bool Bool Bool Bool Bool where
  selectedInputState := false
  selectedFinalState := false
  selectedFirstSystemState := false
  selectedSecondSystemState := true
  selectedInitialObserverState := false
  selectedFirstObserverState := false
  selectedSecondObserverState := true
  selectedFirstRecord := false
  selectedSecondRecord := true
  selectedFirstBranch := false
  selectedSecondBranch := true
  selectedInteraction := false
  selectedRegime := false
  calibratedOn :=
    fun interaction systemState initialObserverState observerState record
        branch regime =>
      interaction = false ∧ initialObserverState = false ∧ regime = false ∧
        systemState = observerState ∧ observerState = record ∧
          record = branch
  inputSuperposes := fun inputState firstSystemState secondSystemState regime =>
    inputState = false ∧ firstSystemState = false ∧
      secondSystemState = true ∧ regime = false
  linearEvolutionApplies := fun interaction regime =>
    interaction = false ∧ regime = false
  containsBranch := fun finalState _branch regime =>
    finalState = false ∧ regime = false
  branchCorrelates :=
    fun finalState branch systemState observerState record regime =>
      finalState = false ∧ regime = false ∧ branch = systemState ∧
        systemState = observerState ∧ observerState = record
  recordDefiniteRelativeTo :=
    fun record observerState branch regime =>
      record = observerState ∧ observerState = branch ∧ regime = false
  globallySelectsSingleOutcome := fun finalState regime =>
    finalState = true ∨ regime = true

def completedRelativeMeasurementModel :=
  relativeWithoutGlobalSelection.selectedModel

theorem branch_relative_records_do_not_imply_one_global_outcome :
    completedRelativeMeasurementModel.recordDefiniteRelativeTo
        false false false false ∧
      completedRelativeMeasurementModel.recordDefiniteRelativeTo
          true true true false ∧
        ¬completedRelativeMeasurementModel.globallySelectsSingleOutcome
          false false := by
  simp [completedRelativeMeasurementModel, relativeWithoutGlobalSelection,
    selectedModel, calculationModelAt]

def uncalibratedContext :
    LinearRelativeStateMeasurementContext
      Bool Bool Bool Bool Bool Bool Bool where
  selectedInputState := false
  selectedFinalState := false
  selectedFirstSystemState := false
  selectedSecondSystemState := true
  selectedInitialObserverState := false
  selectedFirstObserverState := false
  selectedSecondObserverState := true
  selectedFirstRecord := false
  selectedSecondRecord := true
  selectedFirstBranch := false
  selectedSecondBranch := true
  selectedInteraction := false
  selectedRegime := false
  calibratedOn :=
    fun interaction systemState initialObserverState observerState record
        branch regime =>
      interaction = true ∧ initialObserverState = false ∧ regime = false ∧
        systemState = observerState ∧ observerState = record ∧
          record = branch
  inputSuperposes := fun inputState firstSystemState secondSystemState regime =>
    inputState = false ∧ firstSystemState = false ∧
      secondSystemState = true ∧ regime = false
  linearEvolutionApplies := fun interaction regime =>
    interaction = false ∧ regime = false
  containsBranch := fun finalState _branch regime =>
    finalState = false ∧ regime = false
  branchCorrelates :=
    fun finalState branch systemState observerState record regime =>
      finalState = false ∧ regime = false ∧ branch = systemState ∧
        systemState = observerState ∧ observerState = record
  recordDefiniteRelativeTo :=
    fun record observerState branch regime =>
      record = observerState ∧ observerState = branch ∧ regime = false
  globallySelectsSingleOutcome := fun finalState regime =>
    finalState = true ∨ regime = true

def uncalibratedModel :=
  uncalibratedContext.selectedModel

theorem linearity_without_calibration_does_not_make_the_route_applicable :
    uncalibratedModel.linearEvolutionApplies false false ∧
      ¬uncalibratedContext.LinearRelativeStateMeasurementRouteApplicableAt
        uncalibratedModel := by
  refine ⟨?_, ?_⟩
  · simp [uncalibratedModel, uncalibratedContext, selectedModel,
      calculationModelAt]
  intro applicable
  simpa [uncalibratedModel, uncalibratedContext, selectedModel,
    calculationModelAt] using applicable.1.2.2.1

def branchesWithoutRecords :
    LinearRelativeStateMeasurementContext
      Bool Bool Bool Bool Bool Bool Bool where
  selectedInputState := false
  selectedFinalState := false
  selectedFirstSystemState := false
  selectedSecondSystemState := true
  selectedInitialObserverState := false
  selectedFirstObserverState := false
  selectedSecondObserverState := true
  selectedFirstRecord := false
  selectedSecondRecord := true
  selectedFirstBranch := false
  selectedSecondBranch := true
  selectedInteraction := false
  selectedRegime := false
  calibratedOn :=
    fun interaction systemState initialObserverState observerState record
        branch regime =>
      interaction = false ∧ initialObserverState = false ∧ regime = false ∧
        systemState = observerState ∧ observerState = record ∧
          record = branch
  inputSuperposes := fun inputState firstSystemState secondSystemState regime =>
    inputState = false ∧ firstSystemState = false ∧
      secondSystemState = true ∧ regime = false
  linearEvolutionApplies := fun interaction regime =>
    interaction = false ∧ regime = false
  containsBranch := fun finalState _branch regime =>
    finalState = false ∧ regime = false
  branchCorrelates :=
    fun finalState branch systemState observerState record regime =>
      finalState = true ∧ regime = false ∧ branch = systemState ∧
        systemState = observerState ∧ observerState = record
  recordDefiniteRelativeTo :=
    fun record observerState branch regime =>
      record = observerState ∧ observerState = branch ∧ regime = true
  globallySelectsSingleOutcome := fun finalState regime =>
    finalState = true ∨ regime = true

def branchesWithoutRecordsModel :=
  branchesWithoutRecords.selectedModel

theorem containing_two_branches_does_not_establish_measurement_records :
    branchesWithoutRecordsModel.containsBranch false false false ∧
      branchesWithoutRecordsModel.containsBranch false true false ∧
        ¬branchesWithoutRecords.EstablishedLinearRelativeStateMeasurementAt
          branchesWithoutRecordsModel := by
  refine ⟨?_, ?_, ?_⟩
  · simp [branchesWithoutRecordsModel, branchesWithoutRecords, selectedModel,
      calculationModelAt]
  · simp [branchesWithoutRecordsModel, branchesWithoutRecords, selectedModel,
      calculationModelAt]
  intro established
  have nonvacuous :=
    branchesWithoutRecords
      |>.established_measurement_exhibits_nonvacuous_two_branch_route
        established
  rcases nonvacuous with
    ⟨_systemsDistinct, _observersDistinct, _recordsDistinct,
      _branchesDistinct, _firstCalibration, _secondCalibration,
      _superposition, _linearity, _firstContained, _secondContained,
      firstCorrelation, _secondCorrelation, _firstDefinite, _secondDefinite,
      _noGlobalSelection⟩
  simp [branchesWithoutRecordsModel, branchesWithoutRecords, selectedModel,
    calculationModelAt] at firstCorrelation

theorem completed_relative_measurement_is_established :
    relativeWithoutGlobalSelection.EstablishedLinearRelativeStateMeasurementAt
      completedRelativeMeasurementModel := by
  constructor
  · rfl
  simp [LinearRelativeStateMeasurementModel.NonvacuousLinearRelativeStateMeasurementAt,
    completedRelativeMeasurementModel, relativeWithoutGlobalSelection,
    selectedModel, calculationModelAt]

theorem completed_relative_measurement_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    relativeWithoutGlobalSelection.EstablishedLinearRelativeStateMeasurementAt
        completedRelativeMeasurementModel ∧
      (relativeWithoutGlobalSelection
        |>.DirectStructuralLinearRelativeStateMeasurementExplanationAt
          completedRelativeMeasurementModel) ∧
      ¬(relativeWithoutGlobalSelection
        |>.DirectSourceStructuralLinearRelativeStateMeasurementExplanationAt
          completedRelativeMeasurementModel false
            (fun derivation : Bool => derivation = true)) := by
  have established := completed_relative_measurement_is_established
  have route :=
    relativeWithoutGlobalSelection
      |>.established_measurement_exposes_complete_route established
  refine
    ⟨established,
      relativeWithoutGlobalSelection
        |>.applicable_route_realizes_structural_linear_relative_state_measurement_explanation
          route,
      ?_⟩
  intro sourceExplanation
  have sourceRealized :=
    relativeWithoutGlobalSelection
      |>.source_structural_linear_relative_state_measurement_explanation_exposes_derivation
        sourceExplanation
  exact Bool.noConfusion sourceRealized

def completedOperationalObserverContext :
    OperationalObserverContext Bool Bool Bool Bool Bool where
  physicalSystemAt := fun observer regime =>
    observer = false ∧ regime = false
  interactsWithAt := fun interaction observer target regime =>
    interaction = false ∧ observer = false ∧ target = false ∧
      regime = false
  informationProducedByAt := fun interaction information regime =>
    interaction = false ∧ information = false ∧ regime = false
  informationAvailableToAboutAt := fun information observer target regime =>
    information = false ∧ observer = false ∧ target = false ∧
      regime = false

def completedFirstOperationalObserverBridge :
    completedRelativeMeasurementModel.OperationalObserverBridgeAt
      completedOperationalObserverContext false false
        completedRelativeMeasurementModel.firstSystemState
          completedRelativeMeasurementModel.firstObserverState
            completedRelativeMeasurementModel.firstRecord
              completedRelativeMeasurementModel.firstBranch := by
  simp [LinearRelativeStateMeasurementModel.OperationalObserverBridgeAt,
    completedOperationalObserverContext, completedRelativeMeasurementModel,
    relativeWithoutGlobalSelection, selectedModel, calculationModelAt]

theorem completed_measurement_and_bridge_realize_operational_observer :
    completedOperationalObserverContext.OperationalObserverOfAt
      false false completedRelativeMeasurementModel.interaction
        completedRelativeMeasurementModel.firstRecord
          completedRelativeMeasurementModel.regime :=
  relativeWithoutGlobalSelection
    |>.established_measurement_and_first_observer_bridge_realize_operational_observer
      completedOperationalObserverContext
        completed_relative_measurement_is_established
          completedFirstOperationalObserverBridge

def noOperationalObserverContext :
    OperationalObserverContext Bool Bool Bool Bool Bool where
  physicalSystemAt := fun observer regime =>
    observer = true ∧ regime = true
  interactsWithAt := fun interaction observer target regime =>
    interaction = true ∧ observer = true ∧ target = true ∧ regime = true
  informationProducedByAt := fun interaction information regime =>
    interaction = true ∧ information = true ∧ regime = true
  informationAvailableToAboutAt := fun information observer target regime =>
    information = true ∧ observer = true ∧ target = true ∧ regime = true

/--
Even a complete technical two-branch result does not manufacture physical
observer status or information semantics. Those relations must be supplied by
the paper-local bridge.
-/
theorem completed_measurement_without_physical_information_bridge_is_not_operational_observation :
    relativeWithoutGlobalSelection.EstablishedLinearRelativeStateMeasurementAt
        completedRelativeMeasurementModel ∧
      completedRelativeMeasurementModel.FirstRelativeRecordBranchAt ∧
        ¬completedRelativeMeasurementModel.OperationalObserverBridgeAt
          noOperationalObserverContext false false
            completedRelativeMeasurementModel.firstSystemState
              completedRelativeMeasurementModel.firstObserverState
                completedRelativeMeasurementModel.firstRecord
                  completedRelativeMeasurementModel.firstBranch ∧
          ¬noOperationalObserverContext.OperationalObserverOfAt
            false false completedRelativeMeasurementModel.interaction
              completedRelativeMeasurementModel.firstRecord
                completedRelativeMeasurementModel.regime := by
  refine
    ⟨completed_relative_measurement_is_established,
      (relativeWithoutGlobalSelection
        |>.established_measurement_exposes_both_relative_record_branches
          completed_relative_measurement_is_established).1, ?_, ?_⟩
  · simp [LinearRelativeStateMeasurementModel.OperationalObserverBridgeAt,
      noOperationalObserverContext]
  · simp [OperationalObserverContext.OperationalObserverOfAt,
      noOperationalObserverContext]

def rejectedGroundingInterpretation :
    LinearRelativeStateMeasurementInterpretation
      Bool Bool Bool Bool Bool Bool Bool Bool Bool where
  theoryUsesMeasurementModel := fun theory model =>
    theory = true ∧ model.interaction = true
  measurementModelRepresentsWorld := fun model world =>
    model.regime = false ∧ world = false
  theoryClaim := fun theory model _claim =>
    theory = false ∧ model.regime = false
  physicalClaim := fun world model _claim =>
    world = false ∧ model.regime = false

theorem completed_relative_measurement_does_not_supply_grounding :
    relativeWithoutGlobalSelection.EstablishedLinearRelativeStateMeasurementAt
        completedRelativeMeasurementModel ∧
      ¬relativeWithoutGlobalSelection.TheoryModelGroundingAt
        rejectedGroundingInterpretation false false
          completedRelativeMeasurementModel := by
  refine ⟨completed_relative_measurement_is_established, ?_⟩
  intro grounding
  simpa [rejectedGroundingInterpretation, completedRelativeMeasurementModel,
    relativeWithoutGlobalSelection, selectedModel, calculationModelAt]
    using grounding.1.1.2.2

def declaredMeasurementClaimsInterpretation :
    LinearRelativeStateMeasurementInterpretation
      Bool Bool Bool Bool Bool Bool Bool Bool Bool where
  theoryUsesMeasurementModel := fun theory model =>
    theory = false ∧ model.interaction = false
  measurementModelRepresentsWorld := fun model world =>
    model.regime = false ∧ world = false
  theoryClaim := fun theory model _claim =>
    theory = false ∧ model.regime = false
  physicalClaim := fun world model _claim =>
    world = false ∧ model.regime = false

def calibratedSetupWithoutMeasurementRoute :
    branchesWithoutRecords.CalibratedSuperpositionSetupAt
      branchesWithoutRecordsModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp [SelectedAlternativesDistinctAt, branchesWithoutRecordsModel,
      branchesWithoutRecords, selectedModel, calculationModelAt]

def selectedGroundingWithoutMeasurementRoute :
    branchesWithoutRecords.TheoryModelGroundingAt
      declaredMeasurementClaimsInterpretation false false
        branchesWithoutRecordsModel := by
  apply
    branchesWithoutRecords.theory_model_inputs_establish_grounding
      declaredMeasurementClaimsInterpretation
  · exact calibratedSetupWithoutMeasurementRoute
  · simp [declaredMeasurementClaimsInterpretation, branchesWithoutRecordsModel,
      branchesWithoutRecords, selectedModel, calculationModelAt]
  · simp [declaredMeasurementClaimsInterpretation, branchesWithoutRecordsModel,
      branchesWithoutRecords, selectedModel, calculationModelAt]
  · intro _claim _modelClaim
    simp [declaredMeasurementClaimsInterpretation, branchesWithoutRecordsModel,
      branchesWithoutRecords, selectedModel, calculationModelAt]
  · intro _claim _modelClaim
    simp [declaredMeasurementClaimsInterpretation, branchesWithoutRecordsModel,
      branchesWithoutRecords, selectedModel, calculationModelAt]

theorem theory_model_grounding_does_not_supply_relative_measurement_route :
    branchesWithoutRecords.TheoryModelGroundingAt
        declaredMeasurementClaimsInterpretation false false
          branchesWithoutRecordsModel ∧
      ¬(branchesWithoutRecords
        |>.LinearRelativeStateMeasurementRouteApplicableAt
          branchesWithoutRecordsModel) := by
  refine ⟨selectedGroundingWithoutMeasurementRoute, ?_⟩
  intro route
  have calculated := route.2.1 route.1
  simpa [branchesWithoutRecordsModel, branchesWithoutRecords, selectedModel,
    calculationModelAt] using calculated.2.2.1

theorem calibrated_setup_can_ground_without_measurement_outputs :
    branchesWithoutRecords.TheoryModelGroundingAt
        declaredMeasurementClaimsInterpretation false false
          branchesWithoutRecordsModel ∧
      branchesWithoutRecords.CalibratedSuperpositionSetupAt
          branchesWithoutRecordsModel ∧
        ¬branchesWithoutRecordsModel.NonvacuousLinearRelativeStateMeasurementAt ∧
          ¬branchesWithoutRecords.EstablishedLinearRelativeStateMeasurementAt
            branchesWithoutRecordsModel := by
  have noOutput :
      ¬branchesWithoutRecordsModel.NonvacuousLinearRelativeStateMeasurementAt := by
    intro nonvacuous
    rcases nonvacuous with
      ⟨_systemsDistinct, _observersDistinct, _recordsDistinct,
        _branchesDistinct, _firstCalibration, _secondCalibration,
        _superposition, _linearity, _firstContained, _secondContained,
        firstCorrelation, _secondCorrelation, _firstDefinite,
        _secondDefinite, _noGlobalSelection⟩
    simp [branchesWithoutRecordsModel, branchesWithoutRecords, selectedModel,
      calculationModelAt] at firstCorrelation
  refine
    ⟨selectedGroundingWithoutMeasurementRoute,
      calibratedSetupWithoutMeasurementRoute, noOutput, ?_⟩
  intro established
  exact noOutput
    (branchesWithoutRecords
      |>.established_measurement_exhibits_nonvacuous_two_branch_route
        established)

theorem measurement_outputs_without_calibrated_setup_cannot_ground :
    uncalibratedContext.SelectedLinearRelativeStateMeasurementSemanticsAt
        uncalibratedModel ∧
      uncalibratedModel.containsBranch false false false ∧
        uncalibratedModel.containsBranch false true false ∧
          uncalibratedModel.branchCorrelates false false false false false false ∧
            uncalibratedModel.branchCorrelates false true true true true false ∧
              uncalibratedModel.recordDefiniteRelativeTo false false false false ∧
                uncalibratedModel.recordDefiniteRelativeTo true true true false ∧
                  ¬uncalibratedModel.globallySelectsSingleOutcome false false ∧
                    ¬uncalibratedContext.CalibratedSuperpositionSetupAt
                        uncalibratedModel ∧
                      ¬uncalibratedContext.TheoryModelGroundingAt
                        declaredMeasurementClaimsInterpretation false false
                          uncalibratedModel := by
  have noSetup :
      ¬uncalibratedContext.CalibratedSuperpositionSetupAt
        uncalibratedModel := by
    intro setup
    simpa [uncalibratedModel, uncalibratedContext, selectedModel,
      calculationModelAt] using setup.2.2.1
  refine
    ⟨rfl, by simp [uncalibratedModel, uncalibratedContext, selectedModel,
      calculationModelAt],
      by simp [uncalibratedModel, uncalibratedContext, selectedModel,
        calculationModelAt],
      by simp [uncalibratedModel, uncalibratedContext, selectedModel,
        calculationModelAt],
      by simp [uncalibratedModel, uncalibratedContext, selectedModel,
        calculationModelAt],
      by simp [uncalibratedModel, uncalibratedContext, selectedModel,
        calculationModelAt],
      by simp [uncalibratedModel, uncalibratedContext, selectedModel,
        calculationModelAt], ?_, noSetup,
      ?_⟩
  · simp [uncalibratedModel, uncalibratedContext, selectedModel,
      calculationModelAt]
  intro grounding
  exact noSetup
    (uncalibratedContext
      |>.theory_model_grounding_exposes_calibrated_superposition_setup
        declaredMeasurementClaimsInterpretation grounding)

theorem theory_and_world_measurement_claims_do_not_reconstruct_route :
    let context := branchesWithoutRecords
    let interpretation := declaredMeasurementClaimsInterpretation
    let model := branchesWithoutRecordsModel
    let theory := measurementTheoryAt false model
    let world := measurementWorldAt false model
    (∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails theory claim ()) ∧
        (context.toTheoryModelContext interpretation
          |>.trueIn world claim ())) ∧
      ¬context.LinearRelativeStateMeasurementRouteApplicableAt model := by
  dsimp
  constructor
  · intro _claim
    simp [toTheoryModelContext, measurementTheoryAt, measurementWorldAt,
      declaredMeasurementClaimsInterpretation, branchesWithoutRecordsModel,
      branchesWithoutRecords, selectedModel, calculationModelAt]
  · intro route
    have calculated := route.2.1 route.1
    simpa [branchesWithoutRecordsModel, branchesWithoutRecords, selectedModel,
      calculationModelAt] using calculated.2.2.1

/--
An inhabited two-branch measurement used to audit all twenty retained fields.
Every relation is sensitive to the selected measurement data rather than being
uniformly true or false.
-/
def selectedMeasurementSemanticsContext :
    LinearRelativeStateMeasurementContext
      Bool Bool Bool Bool Bool Bool Bool where
  selectedInputState := false
  selectedFinalState := false
  selectedFirstSystemState := false
  selectedSecondSystemState := true
  selectedInitialObserverState := false
  selectedFirstObserverState := false
  selectedSecondObserverState := true
  selectedFirstRecord := false
  selectedSecondRecord := true
  selectedFirstBranch := false
  selectedSecondBranch := true
  selectedInteraction := false
  selectedRegime := false
  calibratedOn :=
    fun interaction systemState initialObserverState observerState record
        branch regime =>
      interaction = false ∧ initialObserverState = false ∧ regime = false ∧
        systemState = observerState ∧ observerState = record ∧ record = branch
  inputSuperposes :=
    fun inputState firstSystemState secondSystemState regime =>
      inputState = false ∧ firstSystemState = false ∧
        secondSystemState = true ∧ regime = false
  linearEvolutionApplies := fun interaction regime =>
    interaction = false ∧ regime = false
  containsBranch := fun finalState _branch regime =>
    finalState = false ∧ regime = false
  branchCorrelates :=
    fun finalState branch systemState observerState record regime =>
      finalState = false ∧ regime = false ∧ branch = systemState ∧
        systemState = observerState ∧ observerState = record
  recordDefiniteRelativeTo := fun record observerState branch regime =>
    record = observerState ∧ observerState = branch ∧ regime = false
  globallySelectsSingleOutcome := fun finalState regime =>
    finalState = true ∨ regime = true

def selectedMeasurementSemanticsModel :=
  selectedMeasurementSemanticsContext.selectedModel

def changedInputStateModel :=
  { selectedMeasurementSemanticsModel with inputState := true }

def changedFinalStateModel :=
  { selectedMeasurementSemanticsModel with finalState := true }

def changedFirstSystemStateModel :=
  { selectedMeasurementSemanticsModel with firstSystemState := true }

def changedSecondSystemStateModel :=
  { selectedMeasurementSemanticsModel with secondSystemState := false }

def changedInitialObserverStateModel :=
  { selectedMeasurementSemanticsModel with initialObserverState := true }

def changedFirstObserverStateModel :=
  { selectedMeasurementSemanticsModel with firstObserverState := true }

def changedSecondObserverStateModel :=
  { selectedMeasurementSemanticsModel with secondObserverState := false }

def changedFirstRecordModel :=
  { selectedMeasurementSemanticsModel with firstRecord := true }

def changedSecondRecordModel :=
  { selectedMeasurementSemanticsModel with secondRecord := false }

def changedFirstBranchModel :=
  { selectedMeasurementSemanticsModel with firstBranch := true }

def changedSecondBranchModel :=
  { selectedMeasurementSemanticsModel with secondBranch := false }

def changedInteractionModel :=
  { selectedMeasurementSemanticsModel with interaction := true }

def changedRegimeModel :=
  { selectedMeasurementSemanticsModel with regime := true }

def changedCalibrationModel :=
  { selectedMeasurementSemanticsModel with
      calibratedOn := fun _ _ _ _ _ _ _ => False }

def changedSuperpositionModel :=
  { selectedMeasurementSemanticsModel with
      inputSuperposes := fun _ _ _ _ => False }

def changedLinearEvolutionModel :=
  { selectedMeasurementSemanticsModel with
      linearEvolutionApplies := fun _ _ => False }

def changedBranchPresenceModel :=
  { selectedMeasurementSemanticsModel with
      containsBranch := fun _ _ _ => False }

def changedBranchCorrelationModel :=
  { selectedMeasurementSemanticsModel with
      branchCorrelates := fun _ _ _ _ _ _ => False }

def changedRelativeRecordModel :=
  { selectedMeasurementSemanticsModel with
      recordDefiniteRelativeTo := fun _ _ _ _ => False }

def changedGlobalSelectionModel :=
  { selectedMeasurementSemanticsModel with
      globallySelectsSingleOutcome := fun _ _ => True }

theorem selected_measurement_model_realizes_nonvacuous_two_branch_route :
    (selectedMeasurementSemanticsContext
      |>.SelectedLinearRelativeStateMeasurementSemanticsAt
        selectedMeasurementSemanticsModel) ∧
      selectedMeasurementSemanticsModel.NonvacuousLinearRelativeStateMeasurementAt := by
  constructor
  · rfl
  · simp [LinearRelativeStateMeasurementModel.NonvacuousLinearRelativeStateMeasurementAt,
      selectedMeasurementSemanticsModel, selectedMeasurementSemanticsContext,
      selectedModel, calculationModelAt]

inductive SelectedMeasurementIndex where
  | inputState
  | finalState
  | firstSystemState
  | secondSystemState
  | initialObserverState
  | firstObserverState
  | secondObserverState
  | firstRecord
  | secondRecord
  | firstBranch
  | secondBranch
  | interaction
  | regime
deriving DecidableEq, Repr

def mutateSelectedMeasurementIndex :
    SelectedMeasurementIndex →
      LinearRelativeStateMeasurementModel
        Bool Bool Bool Bool Bool Bool Bool
  | .inputState => changedInputStateModel
  | .finalState => changedFinalStateModel
  | .firstSystemState => changedFirstSystemStateModel
  | .secondSystemState => changedSecondSystemStateModel
  | .initialObserverState => changedInitialObserverStateModel
  | .firstObserverState => changedFirstObserverStateModel
  | .secondObserverState => changedSecondObserverStateModel
  | .firstRecord => changedFirstRecordModel
  | .secondRecord => changedSecondRecordModel
  | .firstBranch => changedFirstBranchModel
  | .secondBranch => changedSecondBranchModel
  | .interaction => changedInteractionModel
  | .regime => changedRegimeModel

inductive MeasurementRelationComponent where
  | calibration
  | superposition
  | linearEvolution
  | branchPresence
  | branchCorrelation
  | relativeRecord
  | globalSelection
deriving DecidableEq, Repr

def mutateMeasurementRelation :
    MeasurementRelationComponent →
      LinearRelativeStateMeasurementModel
        Bool Bool Bool Bool Bool Bool Bool
  | .calibration => changedCalibrationModel
  | .superposition => changedSuperpositionModel
  | .linearEvolution => changedLinearEvolutionModel
  | .branchPresence => changedBranchPresenceModel
  | .branchCorrelation => changedBranchCorrelationModel
  | .relativeRecord => changedRelativeRecordModel
  | .globalSelection => changedGlobalSelectionModel

theorem all_thirteen_selected_measurement_indices_change_route_used_semantics
    (index : SelectedMeasurementIndex) :
    selectedMeasurementSemanticsModel.NonvacuousLinearRelativeStateMeasurementAt ∧
      ¬((mutateSelectedMeasurementIndex index)
        |>.NonvacuousLinearRelativeStateMeasurementAt) := by
  refine
    ⟨selected_measurement_model_realizes_nonvacuous_two_branch_route.2, ?_⟩
  cases index <;>
    simp [mutateSelectedMeasurementIndex, changedInputStateModel,
      changedFinalStateModel, changedFirstSystemStateModel,
      changedSecondSystemStateModel, changedInitialObserverStateModel,
      changedFirstObserverStateModel, changedSecondObserverStateModel,
      changedFirstRecordModel, changedSecondRecordModel,
      changedFirstBranchModel, changedSecondBranchModel,
      changedInteractionModel, changedRegimeModel,
      LinearRelativeStateMeasurementModel.NonvacuousLinearRelativeStateMeasurementAt,
      selectedMeasurementSemanticsModel, selectedMeasurementSemanticsContext,
      selectedModel, calculationModelAt]

theorem all_seven_measurement_relation_families_change_route_used_semantics
    (component : MeasurementRelationComponent) :
    selectedMeasurementSemanticsModel.NonvacuousLinearRelativeStateMeasurementAt ∧
      ¬((mutateMeasurementRelation component)
        |>.NonvacuousLinearRelativeStateMeasurementAt) := by
  refine
    ⟨selected_measurement_model_realizes_nonvacuous_two_branch_route.2, ?_⟩
  cases component <;>
    simp [mutateMeasurementRelation, changedCalibrationModel,
      changedSuperpositionModel, changedLinearEvolutionModel,
      changedBranchPresenceModel, changedBranchCorrelationModel,
      changedRelativeRecordModel, changedGlobalSelectionModel,
      LinearRelativeStateMeasurementModel.NonvacuousLinearRelativeStateMeasurementAt,
      selectedMeasurementSemanticsModel, selectedMeasurementSemanticsContext,
      selectedModel, calculationModelAt]

theorem selected_measurement_indices_and_relations_are_not_semantically_inert :
    ((selectedMeasurementSemanticsContext
        |>.SelectedLinearRelativeStateMeasurementSemanticsAt
          selectedMeasurementSemanticsModel) ∧
      ¬(selectedMeasurementSemanticsContext
        |>.SelectedLinearRelativeStateMeasurementSemanticsAt
          changedInputStateModel) ∧
      ¬(selectedMeasurementSemanticsContext
        |>.SelectedLinearRelativeStateMeasurementSemanticsAt
          changedFinalStateModel) ∧
      ¬(selectedMeasurementSemanticsContext
        |>.SelectedLinearRelativeStateMeasurementSemanticsAt
          changedFirstSystemStateModel) ∧
      ¬(selectedMeasurementSemanticsContext
        |>.SelectedLinearRelativeStateMeasurementSemanticsAt
          changedSecondSystemStateModel) ∧
      ¬(selectedMeasurementSemanticsContext
        |>.SelectedLinearRelativeStateMeasurementSemanticsAt
          changedInitialObserverStateModel) ∧
      ¬(selectedMeasurementSemanticsContext
        |>.SelectedLinearRelativeStateMeasurementSemanticsAt
          changedFirstObserverStateModel) ∧
      ¬(selectedMeasurementSemanticsContext
        |>.SelectedLinearRelativeStateMeasurementSemanticsAt
          changedSecondObserverStateModel) ∧
      ¬(selectedMeasurementSemanticsContext
        |>.SelectedLinearRelativeStateMeasurementSemanticsAt
          changedFirstRecordModel) ∧
      ¬(selectedMeasurementSemanticsContext
        |>.SelectedLinearRelativeStateMeasurementSemanticsAt
          changedSecondRecordModel) ∧
      ¬(selectedMeasurementSemanticsContext
        |>.SelectedLinearRelativeStateMeasurementSemanticsAt
          changedFirstBranchModel) ∧
      ¬(selectedMeasurementSemanticsContext
        |>.SelectedLinearRelativeStateMeasurementSemanticsAt
          changedSecondBranchModel) ∧
      ¬(selectedMeasurementSemanticsContext
        |>.SelectedLinearRelativeStateMeasurementSemanticsAt
          changedInteractionModel) ∧
      ¬(selectedMeasurementSemanticsContext
        |>.SelectedLinearRelativeStateMeasurementSemanticsAt
          changedRegimeModel)) ∧
    (¬(selectedMeasurementSemanticsContext
        |>.SelectedLinearRelativeStateMeasurementSemanticsAt
          changedCalibrationModel) ∧
      ¬(selectedMeasurementSemanticsContext
        |>.SelectedLinearRelativeStateMeasurementSemanticsAt
          changedSuperpositionModel) ∧
      ¬(selectedMeasurementSemanticsContext
        |>.SelectedLinearRelativeStateMeasurementSemanticsAt
          changedLinearEvolutionModel) ∧
      ¬(selectedMeasurementSemanticsContext
        |>.SelectedLinearRelativeStateMeasurementSemanticsAt
          changedBranchPresenceModel) ∧
      ¬(selectedMeasurementSemanticsContext
        |>.SelectedLinearRelativeStateMeasurementSemanticsAt
          changedBranchCorrelationModel) ∧
      ¬(selectedMeasurementSemanticsContext
        |>.SelectedLinearRelativeStateMeasurementSemanticsAt
          changedRelativeRecordModel) ∧
      ¬(selectedMeasurementSemanticsContext
        |>.SelectedLinearRelativeStateMeasurementSemanticsAt
          changedGlobalSelectionModel)) := by
  constructor
  · refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro retained
      unfold SelectedLinearRelativeStateMeasurementSemanticsAt at retained
      have changed := congrArg (fun model => model.inputState) retained
      simp [selectedMeasurementSemanticsModel, changedInputStateModel,
        selectedMeasurementSemanticsContext, selectedModel,
        calculationModelAt] at changed
    · intro retained
      unfold SelectedLinearRelativeStateMeasurementSemanticsAt at retained
      have changed := congrArg (fun model => model.finalState) retained
      simp [selectedMeasurementSemanticsModel, changedFinalStateModel,
        selectedMeasurementSemanticsContext, selectedModel,
        calculationModelAt] at changed
    · intro retained
      unfold SelectedLinearRelativeStateMeasurementSemanticsAt at retained
      have changed := congrArg (fun model => model.firstSystemState) retained
      simp [selectedMeasurementSemanticsModel, changedFirstSystemStateModel,
        selectedMeasurementSemanticsContext, selectedModel,
        calculationModelAt] at changed
    · intro retained
      unfold SelectedLinearRelativeStateMeasurementSemanticsAt at retained
      have changed := congrArg (fun model => model.secondSystemState) retained
      simp [selectedMeasurementSemanticsModel, changedSecondSystemStateModel,
        selectedMeasurementSemanticsContext, selectedModel,
        calculationModelAt] at changed
    · intro retained
      unfold SelectedLinearRelativeStateMeasurementSemanticsAt at retained
      have changed :=
        congrArg (fun model => model.initialObserverState) retained
      simp [selectedMeasurementSemanticsModel,
        changedInitialObserverStateModel, selectedMeasurementSemanticsContext,
        selectedModel, calculationModelAt] at changed
    · intro retained
      unfold SelectedLinearRelativeStateMeasurementSemanticsAt at retained
      have changed := congrArg (fun model => model.firstObserverState) retained
      simp [selectedMeasurementSemanticsModel, changedFirstObserverStateModel,
        selectedMeasurementSemanticsContext, selectedModel,
        calculationModelAt] at changed
    · intro retained
      unfold SelectedLinearRelativeStateMeasurementSemanticsAt at retained
      have changed :=
        congrArg (fun model => model.secondObserverState) retained
      simp [selectedMeasurementSemanticsModel,
        changedSecondObserverStateModel, selectedMeasurementSemanticsContext,
        selectedModel, calculationModelAt] at changed
    · intro retained
      unfold SelectedLinearRelativeStateMeasurementSemanticsAt at retained
      have changed := congrArg (fun model => model.firstRecord) retained
      simp [selectedMeasurementSemanticsModel, changedFirstRecordModel,
        selectedMeasurementSemanticsContext, selectedModel,
        calculationModelAt] at changed
    · intro retained
      unfold SelectedLinearRelativeStateMeasurementSemanticsAt at retained
      have changed := congrArg (fun model => model.secondRecord) retained
      simp [selectedMeasurementSemanticsModel, changedSecondRecordModel,
        selectedMeasurementSemanticsContext, selectedModel,
        calculationModelAt] at changed
    · intro retained
      unfold SelectedLinearRelativeStateMeasurementSemanticsAt at retained
      have changed := congrArg (fun model => model.firstBranch) retained
      simp [selectedMeasurementSemanticsModel, changedFirstBranchModel,
        selectedMeasurementSemanticsContext, selectedModel,
        calculationModelAt] at changed
    · intro retained
      unfold SelectedLinearRelativeStateMeasurementSemanticsAt at retained
      have changed := congrArg (fun model => model.secondBranch) retained
      simp [selectedMeasurementSemanticsModel, changedSecondBranchModel,
        selectedMeasurementSemanticsContext, selectedModel,
        calculationModelAt] at changed
    · intro retained
      unfold SelectedLinearRelativeStateMeasurementSemanticsAt at retained
      have changed := congrArg (fun model => model.interaction) retained
      simp [selectedMeasurementSemanticsModel, changedInteractionModel,
        selectedMeasurementSemanticsContext, selectedModel,
        calculationModelAt] at changed
    · intro retained
      unfold SelectedLinearRelativeStateMeasurementSemanticsAt at retained
      have changed := congrArg (fun model => model.regime) retained
      simp [selectedMeasurementSemanticsModel, changedRegimeModel,
        selectedMeasurementSemanticsContext, selectedModel,
        calculationModelAt] at changed
  · constructor
    · intro retained
      unfold SelectedLinearRelativeStateMeasurementSemanticsAt at retained
      have fieldEquality :=
        congrArg
          (fun model =>
            model.calibratedOn false false false false false false false)
          retained
      simp [selectedMeasurementSemanticsModel, changedCalibrationModel,
        selectedMeasurementSemanticsContext, selectedModel,
        calculationModelAt]
        at fieldEquality
    · constructor
      · intro retained
        unfold SelectedLinearRelativeStateMeasurementSemanticsAt at retained
        have fieldEquality :=
          congrArg
            (fun model => model.inputSuperposes false false true false)
            retained
        simp [selectedMeasurementSemanticsModel, changedSuperpositionModel,
          selectedMeasurementSemanticsContext, selectedModel,
          calculationModelAt]
          at fieldEquality
      · constructor
        · intro retained
          unfold SelectedLinearRelativeStateMeasurementSemanticsAt at retained
          have fieldEquality :=
            congrArg
              (fun model => model.linearEvolutionApplies false false) retained
          simp [selectedMeasurementSemanticsModel,
            changedLinearEvolutionModel, selectedMeasurementSemanticsContext,
            selectedModel, calculationModelAt] at fieldEquality
        · constructor
          · intro retained
            unfold SelectedLinearRelativeStateMeasurementSemanticsAt
              at retained
            have fieldEquality :=
              congrArg
                (fun model => model.containsBranch false false false) retained
            simp [selectedMeasurementSemanticsModel,
              changedBranchPresenceModel, selectedMeasurementSemanticsContext,
              selectedModel, calculationModelAt] at fieldEquality
          · constructor
            · intro retained
              unfold SelectedLinearRelativeStateMeasurementSemanticsAt
                at retained
              have fieldEquality :=
                congrArg
                  (fun model =>
                    model.branchCorrelates
                      false false false false false false) retained
              simp [selectedMeasurementSemanticsModel,
                changedBranchCorrelationModel,
                selectedMeasurementSemanticsContext, selectedModel,
                calculationModelAt] at fieldEquality
            · constructor
              · intro retained
                unfold SelectedLinearRelativeStateMeasurementSemanticsAt
                  at retained
                have fieldEquality :=
                  congrArg
                    (fun model =>
                      model.recordDefiniteRelativeTo false false false false)
                    retained
                simp [selectedMeasurementSemanticsModel,
                  changedRelativeRecordModel,
                  selectedMeasurementSemanticsContext, selectedModel,
                  calculationModelAt] at fieldEquality
              · intro retained
                unfold SelectedLinearRelativeStateMeasurementSemanticsAt
                  at retained
                have fieldEquality :=
                  congrArg
                    (fun model =>
                      model.globallySelectsSingleOutcome false false) retained
                simp [selectedMeasurementSemanticsModel,
                  changedGlobalSelectionModel,
                  selectedMeasurementSemanticsContext, selectedModel,
                  calculationModelAt] at fieldEquality

inductive PhysicalMeasurementState where
  | everettInitialSuperposition
  | everettFinalEntangledState
  | zehInitialPointerSuperposition
  | zehEnvironmentallyDecoupledState
  | rovelliInitialRelativeDescription
  | rovelliFinalCorrelatedDescription
deriving DecidableEq, Repr

inductive PhysicalMeasurementSystemState where
  | everettSpinUp
  | everettSpinDown
  | zehPointerLeft
  | zehPointerRight
  | rovelliRelativeUp
  | rovelliRelativeDown
deriving DecidableEq, Repr

inductive PhysicalMeasurementObserverState where
  | everettReadyObserver
  | everettUpMemoryObserver
  | everettDownMemoryObserver
  | zehReadyApparatus
  | zehLeftPointerApparatus
  | zehRightPointerApparatus
  | rovelliReadyObserver
  | rovelliUpObserver
  | rovelliDownObserver
deriving DecidableEq, Repr

inductive PhysicalMeasurementRecord where
  | everettUpMemory
  | everettDownMemory
  | zehLeftPointerRecord
  | zehRightPointerRecord
  | rovelliRelativeUpRecord
  | rovelliRelativeDownRecord
deriving DecidableEq, Repr

inductive PhysicalMeasurementBranch where
  | everettUpMemoryBranch
  | everettDownMemoryBranch
  | zehLeftPointerBranch
  | zehRightPointerBranch
  | rovelliRelativeUpBranch
  | rovelliRelativeDownBranch
deriving DecidableEq, Repr

inductive PhysicalMeasurementInteraction where
  | everettUnitarySpinCoupling
  | zehEnvironmentalPointerCoupling
  | rovelliSystemObserverCoupling
  | rovelliObserverRecordComparison
deriving DecidableEq, Repr

inductive PhysicalMeasurementRegime where
  | closedEverettUnitaryEvolution
  | environmentallyDecoupledPointer
  | observerRelativeCorrelation
  | observerRecordComparison
deriving DecidableEq, Repr

def physicalEverettRelativeMeasurementContext :
    LinearRelativeStateMeasurementContext
      PhysicalMeasurementState PhysicalMeasurementSystemState
      PhysicalMeasurementObserverState PhysicalMeasurementRecord
      PhysicalMeasurementBranch PhysicalMeasurementInteraction
      PhysicalMeasurementRegime where
  selectedInputState := .everettInitialSuperposition
  selectedFinalState := .everettFinalEntangledState
  selectedFirstSystemState := .everettSpinUp
  selectedSecondSystemState := .everettSpinDown
  selectedInitialObserverState := .everettReadyObserver
  selectedFirstObserverState := .everettUpMemoryObserver
  selectedSecondObserverState := .everettDownMemoryObserver
  selectedFirstRecord := .everettUpMemory
  selectedSecondRecord := .everettDownMemory
  selectedFirstBranch := .everettUpMemoryBranch
  selectedSecondBranch := .everettDownMemoryBranch
  selectedInteraction := .everettUnitarySpinCoupling
  selectedRegime := .closedEverettUnitaryEvolution
  calibratedOn :=
    fun interaction systemState initialObserver observerState record
        branch regime =>
      match interaction, systemState, initialObserver, observerState,
          record, branch, regime with
      | .everettUnitarySpinCoupling, .everettSpinUp,
          .everettReadyObserver, .everettUpMemoryObserver,
          .everettUpMemory, .everettUpMemoryBranch,
          .closedEverettUnitaryEvolution => True
      | .everettUnitarySpinCoupling, .everettSpinDown,
          .everettReadyObserver, .everettDownMemoryObserver,
          .everettDownMemory, .everettDownMemoryBranch,
          .closedEverettUnitaryEvolution => True
      | .zehEnvironmentalPointerCoupling, .zehPointerLeft,
          .zehReadyApparatus, .zehLeftPointerApparatus,
          .zehLeftPointerRecord, .zehLeftPointerBranch,
          .environmentallyDecoupledPointer => True
      | .zehEnvironmentalPointerCoupling, .zehPointerRight,
          .zehReadyApparatus, .zehRightPointerApparatus,
          .zehRightPointerRecord, .zehRightPointerBranch,
          .environmentallyDecoupledPointer => True
      | .rovelliSystemObserverCoupling, .rovelliRelativeUp,
          .rovelliReadyObserver, .rovelliUpObserver,
          .rovelliRelativeUpRecord, .rovelliRelativeUpBranch,
          .observerRelativeCorrelation => True
      | .rovelliSystemObserverCoupling, .rovelliRelativeDown,
          .rovelliReadyObserver, .rovelliDownObserver,
          .rovelliRelativeDownRecord, .rovelliRelativeDownBranch,
          .observerRelativeCorrelation => True
      | _, _, _, _, _, _, _ => False
  inputSuperposes := fun state first second regime =>
    match state, first, second, regime with
    | .everettInitialSuperposition, .everettSpinUp, .everettSpinDown,
        .closedEverettUnitaryEvolution => True
    | .zehInitialPointerSuperposition, .zehPointerLeft, .zehPointerRight,
        .environmentallyDecoupledPointer => True
    | .rovelliInitialRelativeDescription, .rovelliRelativeUp,
        .rovelliRelativeDown, .observerRelativeCorrelation => True
    | _, _, _, _ => False
  linearEvolutionApplies := fun interaction regime =>
    match interaction, regime with
    | .everettUnitarySpinCoupling, .closedEverettUnitaryEvolution => True
    | .zehEnvironmentalPointerCoupling,
        .environmentallyDecoupledPointer => True
    | .rovelliSystemObserverCoupling, .observerRelativeCorrelation => True
    | _, _ => False
  containsBranch := fun state branch regime =>
    match state, branch, regime with
    | .everettFinalEntangledState, .everettUpMemoryBranch,
        .closedEverettUnitaryEvolution => True
    | .everettFinalEntangledState, .everettDownMemoryBranch,
        .closedEverettUnitaryEvolution => True
    | .zehEnvironmentallyDecoupledState, .zehLeftPointerBranch,
        .environmentallyDecoupledPointer => True
    | .zehEnvironmentallyDecoupledState, .zehRightPointerBranch,
        .environmentallyDecoupledPointer => True
    | .rovelliFinalCorrelatedDescription, .rovelliRelativeUpBranch,
        .observerRelativeCorrelation => True
    | .rovelliFinalCorrelatedDescription, .rovelliRelativeDownBranch,
        .observerRelativeCorrelation => True
    | _, _, _ => False
  branchCorrelates :=
    fun state branch systemState observerState record regime =>
      match state, branch, systemState, observerState, record, regime with
      | .everettFinalEntangledState, .everettUpMemoryBranch,
          .everettSpinUp, .everettUpMemoryObserver,
          .everettUpMemory, .closedEverettUnitaryEvolution => True
      | .everettFinalEntangledState, .everettDownMemoryBranch,
          .everettSpinDown, .everettDownMemoryObserver,
          .everettDownMemory, .closedEverettUnitaryEvolution => True
      | .zehEnvironmentallyDecoupledState, .zehLeftPointerBranch,
          .zehPointerLeft, .zehLeftPointerApparatus,
          .zehLeftPointerRecord, .environmentallyDecoupledPointer => True
      | .zehEnvironmentallyDecoupledState, .zehRightPointerBranch,
          .zehPointerRight, .zehRightPointerApparatus,
          .zehRightPointerRecord, .environmentallyDecoupledPointer => True
      | .rovelliFinalCorrelatedDescription, .rovelliRelativeUpBranch,
          .rovelliRelativeUp, .rovelliUpObserver,
          .rovelliRelativeUpRecord, .observerRelativeCorrelation => True
      | .rovelliFinalCorrelatedDescription, .rovelliRelativeDownBranch,
          .rovelliRelativeDown, .rovelliDownObserver,
          .rovelliRelativeDownRecord, .observerRelativeCorrelation => True
      | _, _, _, _, _, _ => False
  recordDefiniteRelativeTo := fun record observerState branch regime =>
    match record, observerState, branch, regime with
    | .everettUpMemory, .everettUpMemoryObserver,
        .everettUpMemoryBranch, .closedEverettUnitaryEvolution => True
    | .everettDownMemory, .everettDownMemoryObserver,
        .everettDownMemoryBranch, .closedEverettUnitaryEvolution => True
    | .zehLeftPointerRecord, .zehLeftPointerApparatus,
        .zehLeftPointerBranch, .environmentallyDecoupledPointer => True
    | .zehRightPointerRecord, .zehRightPointerApparatus,
        .zehRightPointerBranch, .environmentallyDecoupledPointer => True
    | .rovelliRelativeUpRecord, .rovelliUpObserver,
        .rovelliRelativeUpBranch, .observerRelativeCorrelation => True
    | .rovelliRelativeDownRecord, .rovelliDownObserver,
        .rovelliRelativeDownBranch, .observerRelativeCorrelation => True
    | _, _, _, _ => False
  globallySelectsSingleOutcome := fun state regime =>
    match state, regime with
    | .everettFinalEntangledState, .closedEverettUnitaryEvolution => False
    | .zehEnvironmentallyDecoupledState,
        .environmentallyDecoupledPointer => False
    | .rovelliFinalCorrelatedDescription,
        .observerRelativeCorrelation => False
    | _, _ => True

def physicalEverettRelativeMeasurementModel :=
  physicalEverettRelativeMeasurementContext.selectedModel

def physicalUncalibratedEverettMeasurementContext :
    LinearRelativeStateMeasurementContext
      PhysicalMeasurementState PhysicalMeasurementSystemState
      PhysicalMeasurementObserverState PhysicalMeasurementRecord
      PhysicalMeasurementBranch PhysicalMeasurementInteraction
      PhysicalMeasurementRegime :=
  { physicalEverettRelativeMeasurementContext with
    calibratedOn := fun interaction systemState initialObserver
        observerState record branch regime =>
      match interaction, systemState, initialObserver, observerState,
          record, branch, regime with
      | .zehEnvironmentalPointerCoupling, .zehPointerLeft,
          .zehReadyApparatus, .zehLeftPointerApparatus,
          .zehLeftPointerRecord, .zehLeftPointerBranch,
          .environmentallyDecoupledPointer => True
      | .zehEnvironmentalPointerCoupling, .zehPointerRight,
          .zehReadyApparatus, .zehRightPointerApparatus,
          .zehRightPointerRecord, .zehRightPointerBranch,
          .environmentallyDecoupledPointer => True
      | _, _, _, _, _, _, _ => False }

def physicalUncalibratedEverettMeasurementModel :=
  physicalUncalibratedEverettMeasurementContext.selectedModel

def physicalEverettBranchesWithoutRelativeRecordsContext :
    LinearRelativeStateMeasurementContext
      PhysicalMeasurementState PhysicalMeasurementSystemState
      PhysicalMeasurementObserverState PhysicalMeasurementRecord
      PhysicalMeasurementBranch PhysicalMeasurementInteraction
      PhysicalMeasurementRegime :=
  { physicalEverettRelativeMeasurementContext with
    recordDefiniteRelativeTo := fun record observerState branch regime =>
      match record, observerState, branch, regime with
      | .zehLeftPointerRecord, .zehLeftPointerApparatus,
          .zehLeftPointerBranch, .environmentallyDecoupledPointer => True
      | .zehRightPointerRecord, .zehRightPointerApparatus,
          .zehRightPointerBranch, .environmentallyDecoupledPointer => True
      | _, _, _, _ => False }

def physicalEverettBranchesWithoutRelativeRecordsModel :=
  physicalEverettBranchesWithoutRelativeRecordsContext.selectedModel

def physicalEverettGloballySelectedOutcomeContext :
    LinearRelativeStateMeasurementContext
      PhysicalMeasurementState PhysicalMeasurementSystemState
      PhysicalMeasurementObserverState PhysicalMeasurementRecord
      PhysicalMeasurementBranch PhysicalMeasurementInteraction
      PhysicalMeasurementRegime :=
  { physicalEverettRelativeMeasurementContext with
    globallySelectsSingleOutcome := fun state regime =>
      match state, regime with
      | .everettFinalEntangledState, .closedEverettUnitaryEvolution => True
      | _, _ => False }

def physicalEverettGloballySelectedOutcomeModel :=
  physicalEverettGloballySelectedOutcomeContext.selectedModel

def physicalZehPointerMeasurementControlContext :
    LinearRelativeStateMeasurementContext
      PhysicalMeasurementState PhysicalMeasurementSystemState
      PhysicalMeasurementObserverState PhysicalMeasurementRecord
      PhysicalMeasurementBranch PhysicalMeasurementInteraction
      PhysicalMeasurementRegime :=
  { physicalEverettRelativeMeasurementContext with
    selectedInputState := .zehInitialPointerSuperposition
    selectedFinalState := .zehEnvironmentallyDecoupledState
    selectedFirstSystemState := .zehPointerLeft
    selectedSecondSystemState := .zehPointerRight
    selectedInitialObserverState := .zehReadyApparatus
    selectedFirstObserverState := .zehLeftPointerApparatus
    selectedSecondObserverState := .zehRightPointerApparatus
    selectedFirstRecord := .zehLeftPointerRecord
    selectedSecondRecord := .zehRightPointerRecord
    selectedFirstBranch := .zehLeftPointerBranch
    selectedSecondBranch := .zehRightPointerBranch
    selectedInteraction := .zehEnvironmentalPointerCoupling
    selectedRegime := .environmentallyDecoupledPointer }

def physicalZehPointerMeasurementControlModel :=
  physicalZehPointerMeasurementControlContext.selectedModel

def physicalRovelliRelativeMeasurementControlContext :
    LinearRelativeStateMeasurementContext
      PhysicalMeasurementState PhysicalMeasurementSystemState
      PhysicalMeasurementObserverState PhysicalMeasurementRecord
      PhysicalMeasurementBranch PhysicalMeasurementInteraction
      PhysicalMeasurementRegime :=
  { physicalEverettRelativeMeasurementContext with
    selectedInputState := .rovelliInitialRelativeDescription
    selectedFinalState := .rovelliFinalCorrelatedDescription
    selectedFirstSystemState := .rovelliRelativeUp
    selectedSecondSystemState := .rovelliRelativeDown
    selectedInitialObserverState := .rovelliReadyObserver
    selectedFirstObserverState := .rovelliUpObserver
    selectedSecondObserverState := .rovelliDownObserver
    selectedFirstRecord := .rovelliRelativeUpRecord
    selectedSecondRecord := .rovelliRelativeDownRecord
    selectedFirstBranch := .rovelliRelativeUpBranch
    selectedSecondBranch := .rovelliRelativeDownBranch
    selectedInteraction := .rovelliSystemObserverCoupling
    selectedRegime := .observerRelativeCorrelation }

def physicalRovelliRelativeMeasurementControlModel :=
  physicalRovelliRelativeMeasurementControlContext.selectedModel

def physicalInterbranchCoherenceSuppressed :
    PhysicalMeasurementBranch → PhysicalMeasurementBranch →
      PhysicalMeasurementRegime → Prop
  | .zehLeftPointerBranch, .zehRightPointerBranch,
      .environmentallyDecoupledPointer => True
  | .zehRightPointerBranch, .zehLeftPointerBranch,
      .environmentallyDecoupledPointer => True
  | _, _, _ => False

inductive PhysicalMeasurementObserverSystem where
  | everettInternalObserver
  | zehMacroscopicApparatus
  | rovelliFirstObserver
  | rovelliSecondObserver
deriving DecidableEq, Repr

inductive PhysicalMeasurementTargetSystem where
  | everettSpinSystem
  | zehPointerSystem
  | rovelliMeasuredSystem
  | rovelliFirstObserverRecord
deriving DecidableEq, Repr

def physicalOperationalMeasurementObserverContext :
    OperationalObserverContext
      PhysicalMeasurementObserverSystem PhysicalMeasurementTargetSystem
      PhysicalMeasurementInteraction PhysicalMeasurementRecord
      PhysicalMeasurementRegime where
  physicalSystemAt := fun observer regime =>
    match observer, regime with
    | .everettInternalObserver, .closedEverettUnitaryEvolution => True
    | .zehMacroscopicApparatus, .environmentallyDecoupledPointer => True
    | .rovelliFirstObserver, .observerRelativeCorrelation => True
    | .rovelliSecondObserver, .observerRecordComparison => True
    | _, _ => False
  interactsWithAt := fun interaction observer target regime =>
    match interaction, observer, target, regime with
    | .everettUnitarySpinCoupling, .everettInternalObserver,
        .everettSpinSystem, .closedEverettUnitaryEvolution => True
    | .zehEnvironmentalPointerCoupling, .zehMacroscopicApparatus,
        .zehPointerSystem, .environmentallyDecoupledPointer => True
    | .rovelliSystemObserverCoupling, .rovelliFirstObserver,
        .rovelliMeasuredSystem, .observerRelativeCorrelation => True
    | .rovelliObserverRecordComparison, .rovelliSecondObserver,
        .rovelliFirstObserverRecord, .observerRecordComparison => True
    | _, _, _, _ => False
  informationProducedByAt := fun interaction record regime =>
    match interaction, record, regime with
    | .everettUnitarySpinCoupling, .everettUpMemory,
        .closedEverettUnitaryEvolution => True
    | .everettUnitarySpinCoupling, .everettDownMemory,
        .closedEverettUnitaryEvolution => True
    | .zehEnvironmentalPointerCoupling, .zehLeftPointerRecord,
        .environmentallyDecoupledPointer => True
    | .zehEnvironmentalPointerCoupling, .zehRightPointerRecord,
        .environmentallyDecoupledPointer => True
    | .rovelliSystemObserverCoupling, .rovelliRelativeUpRecord,
        .observerRelativeCorrelation => True
    | .rovelliSystemObserverCoupling, .rovelliRelativeDownRecord,
        .observerRelativeCorrelation => True
    | .rovelliObserverRecordComparison, .rovelliRelativeUpRecord,
        .observerRecordComparison => True
    | .rovelliObserverRecordComparison, .rovelliRelativeDownRecord,
        .observerRecordComparison => True
    | _, _, _ => False
  informationAvailableToAboutAt := fun record observer target regime =>
    match record, observer, target, regime with
    | .everettUpMemory, .everettInternalObserver,
        .everettSpinSystem, .closedEverettUnitaryEvolution => True
    | .everettDownMemory, .everettInternalObserver,
        .everettSpinSystem, .closedEverettUnitaryEvolution => True
    | .zehLeftPointerRecord, .zehMacroscopicApparatus,
        .zehPointerSystem, .environmentallyDecoupledPointer => True
    | .zehRightPointerRecord, .zehMacroscopicApparatus,
        .zehPointerSystem, .environmentallyDecoupledPointer => True
    | .rovelliRelativeUpRecord, .rovelliFirstObserver,
        .rovelliMeasuredSystem, .observerRelativeCorrelation => True
    | .rovelliRelativeDownRecord, .rovelliFirstObserver,
        .rovelliMeasuredSystem, .observerRelativeCorrelation => True
    | .rovelliRelativeUpRecord, .rovelliSecondObserver,
        .rovelliFirstObserverRecord, .observerRecordComparison => True
    | .rovelliRelativeDownRecord, .rovelliSecondObserver,
        .rovelliFirstObserverRecord, .observerRecordComparison => True
    | _, _, _, _ => False

def physicalObserverWithoutRecordAccessContext :
    OperationalObserverContext
      PhysicalMeasurementObserverSystem PhysicalMeasurementTargetSystem
      PhysicalMeasurementInteraction PhysicalMeasurementRecord
      PhysicalMeasurementRegime :=
  { physicalOperationalMeasurementObserverContext with
    informationAvailableToAboutAt := fun _ _ _ _ => False }

def physicalObserverRecordsComparedAt :
    PhysicalMeasurementObserverSystem → PhysicalMeasurementObserverSystem →
      PhysicalMeasurementInteraction → PhysicalMeasurementRegime → Prop
  | .rovelliFirstObserver, .rovelliSecondObserver,
      .rovelliObserverRecordComparison, .observerRecordComparison => True
  | _, _, _, _ => False

theorem
    relative_measurement_distinguishes_observers_records_branches_decoherence_and_comparison :
    physicalEverettRelativeMeasurementModel.finalState ≠
        physicalZehPointerMeasurementControlModel.finalState ∧
      physicalZehPointerMeasurementControlModel.finalState ≠
          physicalRovelliRelativeMeasurementControlModel.finalState ∧
        physicalEverettRelativeMeasurementModel.firstSystemState ≠
            physicalEverettRelativeMeasurementModel.secondSystemState ∧
          physicalEverettRelativeMeasurementModel.firstObserverState ≠
              physicalEverettRelativeMeasurementModel.secondObserverState ∧
            physicalEverettRelativeMeasurementModel.firstRecord ≠
                physicalEverettRelativeMeasurementModel.secondRecord ∧
              physicalEverettRelativeMeasurementModel.firstBranch ≠
                  physicalEverettRelativeMeasurementModel.secondBranch ∧
                physicalEverettRelativeMeasurementModel.interaction ≠
                    physicalZehPointerMeasurementControlModel.interaction ∧
                  physicalZehPointerMeasurementControlModel.interaction ≠
                      physicalRovelliRelativeMeasurementControlModel.interaction ∧
                    physicalInterbranchCoherenceSuppressed
                        .zehLeftPointerBranch .zehRightPointerBranch
                          .environmentallyDecoupledPointer ∧
                      physicalZehPointerMeasurementControlModel.containsBranch
                          .zehEnvironmentallyDecoupledState
                            .zehLeftPointerBranch
                              .environmentallyDecoupledPointer ∧
                        physicalZehPointerMeasurementControlModel.containsBranch
                            .zehEnvironmentallyDecoupledState
                              .zehRightPointerBranch
                                .environmentallyDecoupledPointer ∧
                          ¬physicalZehPointerMeasurementControlModel.globallySelectsSingleOutcome
                              .zehEnvironmentallyDecoupledState
                                .environmentallyDecoupledPointer ∧
                            ¬physicalInterbranchCoherenceSuppressed
                                .everettUpMemoryBranch .everettDownMemoryBranch
                                  .closedEverettUnitaryEvolution ∧
                              ¬physicalUncalibratedEverettMeasurementModel.calibratedOn
                                  .everettUnitarySpinCoupling .everettSpinUp
                                    .everettReadyObserver
                                      .everettUpMemoryObserver .everettUpMemory
                                        .everettUpMemoryBranch
                                          .closedEverettUnitaryEvolution ∧
                                ¬physicalUncalibratedEverettMeasurementModel.NonvacuousLinearRelativeStateMeasurementAt ∧
                                  ¬physicalEverettBranchesWithoutRelativeRecordsModel.recordDefiniteRelativeTo
                                      .everettUpMemory .everettUpMemoryObserver
                                        .everettUpMemoryBranch
                                          .closedEverettUnitaryEvolution ∧
                                    ¬physicalEverettBranchesWithoutRelativeRecordsModel.NonvacuousLinearRelativeStateMeasurementAt ∧
                                      physicalEverettGloballySelectedOutcomeModel.globallySelectsSingleOutcome
                                          .everettFinalEntangledState
                                            .closedEverettUnitaryEvolution ∧
                                        ¬physicalEverettGloballySelectedOutcomeModel.NonvacuousLinearRelativeStateMeasurementAt ∧
                                          physicalOperationalMeasurementObserverContext.OperationalObserverOfAt
                                              .everettInternalObserver
                                                .everettSpinSystem
                                                  .everettUnitarySpinCoupling
                                                    .everettUpMemory
                                                      .closedEverettUnitaryEvolution ∧
                                            physicalOperationalMeasurementObserverContext.OperationalObserverOfAt
                                                .rovelliFirstObserver
                                                  .rovelliMeasuredSystem
                                                    .rovelliSystemObserverCoupling
                                                      .rovelliRelativeUpRecord
                                                        .observerRelativeCorrelation ∧
                                              ¬physicalObserverRecordsComparedAt
                                                  .rovelliFirstObserver
                                                    .rovelliSecondObserver
                                                      .rovelliSystemObserverCoupling
                                                        .observerRelativeCorrelation ∧
                                                physicalObserverRecordsComparedAt
                                                    .rovelliFirstObserver
                                                      .rovelliSecondObserver
                                                        .rovelliObserverRecordComparison
                                                          .observerRecordComparison ∧
                                                  physicalOperationalMeasurementObserverContext.OperationalObserverOfAt
                                                      .rovelliSecondObserver
                                                        .rovelliFirstObserverRecord
                                                          .rovelliObserverRecordComparison
                                                            .rovelliRelativeUpRecord
                                                              .observerRecordComparison ∧
                                                    ¬physicalObserverWithoutRecordAccessContext.OperationalObserverOfAt
                                                        .everettInternalObserver
                                                          .everettSpinSystem
                                                            .everettUnitarySpinCoupling
                                                              .everettUpMemory
                                                                .closedEverettUnitaryEvolution ∧
                                                      physicalEverettRelativeMeasurementContext.EstablishedLinearRelativeStateMeasurementAt
                                                          physicalEverettRelativeMeasurementModel ∧
                                                        physicalZehPointerMeasurementControlContext.EstablishedLinearRelativeStateMeasurementAt
                                                            physicalZehPointerMeasurementControlModel ∧
                                                          physicalRovelliRelativeMeasurementControlContext.EstablishedLinearRelativeStateMeasurementAt
                                                              physicalRovelliRelativeMeasurementControlModel := by
  simp [physicalEverettRelativeMeasurementModel,
    physicalEverettRelativeMeasurementContext,
    physicalUncalibratedEverettMeasurementModel,
    physicalUncalibratedEverettMeasurementContext,
    physicalEverettBranchesWithoutRelativeRecordsModel,
    physicalEverettBranchesWithoutRelativeRecordsContext,
    physicalEverettGloballySelectedOutcomeModel,
    physicalEverettGloballySelectedOutcomeContext,
    physicalZehPointerMeasurementControlModel,
    physicalZehPointerMeasurementControlContext,
    physicalRovelliRelativeMeasurementControlModel,
    physicalRovelliRelativeMeasurementControlContext,
    physicalInterbranchCoherenceSuppressed,
    physicalOperationalMeasurementObserverContext,
    physicalObserverWithoutRecordAccessContext,
    physicalObserverRecordsComparedAt,
    EstablishedLinearRelativeStateMeasurementAt,
    SelectedLinearRelativeStateMeasurementSemanticsAt,
    LinearRelativeStateMeasurementModel.NonvacuousLinearRelativeStateMeasurementAt,
    OperationalObserverContext.OperationalObserverOfAt,
    selectedModel, calculationModelAt]

open PhysicsLogic.Philosophy.EpistemicStatus

noncomputable section

inductive PhysicalRelativeMeasurementSource where
  | everett1957
  | zeh1970
  | rovelli1996
deriving DecidableEq, Repr

inductive PhysicalRelativeMeasurementDerivation where
  | calibratedUnitaryRelativeStateEvolution
  | orthogonalBranchMeasureAdditivity
  | repeatedObservationMemoryTree
  | vonNeumannPointerBlockAndPhaseAveraging
  | environmentCorrelatedReducedPointerState
  | observerRelativeCorrelationAndRecordComparison
  | finiteRelevantInformationAndNewQuestions
deriving DecidableEq, Repr

inductive PhysicalRelativeMeasurementBranch where
  | calibratedTwoBranchSuperposition
  | normalizedSquareAmplitudeWeights
  | repeatedMemoryBranchProducts
  | pointerCoefficientBlock
  | diagonalReducedDensityWithoutCollapse
  | environmentOverlapSuppression
  | measurementKnownWithoutOutcomeKnowledge
  | observerComparisonCreatesRecordAgreement
  | informationPostulatesWithoutReconstruction
deriving DecidableEq, Repr

inductive PhysicalRelativeMeasurementScopeClaim where
  | unitaryCalibrationRetainsBothObserverRecordBranches
  | branchMeasureRequiresAdditivityAndSquareAmplitude
  | repeatedObservationRetainsDistinctMemorySequences
  | diagonalReducedDensityDoesNotSelectAnOutcome
  | environmentalDecorrelationIsNotLiteralGlobalCollapse
  | aSecondObserverCanKnowMeasurementWithoutKnowingItsOutcome
  | observerAgreementRequiresASeparatePhysicalComparison
  | twoInformationPostulatesDoNotReconstructQuantumTheory
  | universalWaveFunctionSelectsOneAbsoluteOutcome
  | squareAmplitudeMeasureAloneProvesEveryProbabilityInterpretation
  | densityMatrixDiagonalityUniquelyDeterminesAnEnsemble
  | finiteEnvironmentSuppressionProvesExactIrreversibility
  | physicalObservationRequiresConsciousness
  | boundedInformationPostulatesAloneProveHilbertSpaceQuantumTheory
deriving DecidableEq, Repr

structure PhysicalRelativeMeasurementReadout where
  source : PhysicalRelativeMeasurementSource
  derivation : PhysicalRelativeMeasurementDerivation
  branch : PhysicalRelativeMeasurementBranch
  model :
    LinearRelativeStateMeasurementModel
      PhysicalMeasurementState PhysicalMeasurementSystemState
      PhysicalMeasurementObserverState PhysicalMeasurementRecord
      PhysicalMeasurementBranch PhysicalMeasurementInteraction
      PhysicalMeasurementRegime
  firstInputAmplitudeValue : Complex
  secondInputAmplitudeValue : Complex
  firstCorrelatedAmplitudeValue : Complex
  secondCorrelatedAmplitudeValue : Complex
  firstBranchWeightValue : Real
  secondBranchWeightValue : Real
  branchMeasureNormalizationValue : Real
  compositeBranchWeightValue : Real
  repeatedUpUpWeightValue : Real
  repeatedUpDownWeightValue : Real
  repeatedDownUpWeightValue : Real
  repeatedDownDownWeightValue : Real
  memorySequenceCountValue : Nat
  pointerDiagonalFirstCoefficientValue : Complex
  pointerDiagonalSecondCoefficientValue : Complex
  pointerOffDiagonalCoefficientValue : Complex
  firstCorrelatedPointerCoefficientValue : Complex
  secondCorrelatedPointerCoefficientValue : Complex
  globalInterbranchCoherenceValue : Real
  environmentBranchOverlapValue : Real
  reducedInterbranchCoherenceValue : Real
  reducedFirstDiagonalWeightValue : Real
  reducedSecondDiagonalWeightValue : Real
  compatiblePreparationEnsembleCountValue : Nat
  firstMatchedCorrelationEigenvalue : Real
  secondMatchedCorrelationEigenvalue : Real
  firstCrossedCorrelationEigenvalue : Real
  secondCrossedCorrelationEigenvalue : Real
  correlationCheckEigenvalue : Real
  maximumRelevantInformationBitsValue : Nat
  selectedHilbertDimensionValue : Nat
  questionStepValue : Nat
  nextQuestionIndexValue : Nat
  extraReconstructionAssumptionCountValue : Nat
  globallySelectedUniqueOutcome : Bool
  globalUnitaryEvolutionRetained : Bool
  observerRecordDefiniteWithinBranch : Bool
  phaseAveragedDensitySelectsOutcome : Bool
  exactEnvironmentalIrreversibilityProved : Bool
  secondObserverKnowsMeasurementOccurred : Bool
  secondObserverKnowsWhichOutcome : Bool
  physicalRecordComparisonPerformed : Bool
  comparisonRecordsAgree : Bool
  observerMustBeConscious : Bool
  quantumFormalismReconstructedFromTwoPostulates : Bool

def PhysicalEverettCalibratedRelativeBranchesAt
    (readout : PhysicalRelativeMeasurementReadout) : Prop :=
  readout.source = .everett1957 ∧
    readout.derivation = .calibratedUnitaryRelativeStateEvolution ∧
      readout.branch = .calibratedTwoBranchSuperposition ∧
        readout.model = physicalEverettRelativeMeasurementModel ∧
          readout.firstInputAmplitudeValue ≠ 0 ∧
            readout.secondInputAmplitudeValue ≠ 0 ∧
              readout.firstCorrelatedAmplitudeValue =
                  readout.firstInputAmplitudeValue ∧
                readout.secondCorrelatedAmplitudeValue =
                    readout.secondInputAmplitudeValue ∧
                  readout.observerRecordDefiniteWithinBranch = true ∧
                    readout.globallySelectedUniqueOutcome = false ∧
                      readout.globalUnitaryEvolutionRetained = true

def PhysicalEverettSquareAmplitudeMeasureAt
    (readout : PhysicalRelativeMeasurementReadout) : Prop :=
  readout.source = .everett1957 ∧
    readout.derivation = .orthogonalBranchMeasureAdditivity ∧
      readout.branch = .normalizedSquareAmplitudeWeights ∧
        readout.model = physicalEverettRelativeMeasurementModel ∧
          0 < readout.branchMeasureNormalizationValue ∧
            readout.firstBranchWeightValue =
                readout.branchMeasureNormalizationValue *
                  Complex.normSq readout.firstInputAmplitudeValue ∧
              readout.secondBranchWeightValue =
                  readout.branchMeasureNormalizationValue *
                    Complex.normSq readout.secondInputAmplitudeValue ∧
                readout.compositeBranchWeightValue =
                    readout.firstBranchWeightValue +
                      readout.secondBranchWeightValue ∧
                  readout.compositeBranchWeightValue = 1

def PhysicalEverettRepeatedMemoryBranchProductsAt
    (readout : PhysicalRelativeMeasurementReadout) : Prop :=
  readout.source = .everett1957 ∧
    readout.derivation = .repeatedObservationMemoryTree ∧
      readout.branch = .repeatedMemoryBranchProducts ∧
        readout.model = physicalEverettRelativeMeasurementModel ∧
          readout.memorySequenceCountValue = 4 ∧
            readout.repeatedUpUpWeightValue =
                readout.firstBranchWeightValue ^ 2 ∧
              readout.repeatedUpDownWeightValue =
                  readout.firstBranchWeightValue *
                    readout.secondBranchWeightValue ∧
                readout.repeatedDownUpWeightValue =
                    readout.secondBranchWeightValue *
                      readout.firstBranchWeightValue ∧
                  readout.repeatedDownDownWeightValue =
                      readout.secondBranchWeightValue ^ 2 ∧
                    readout.repeatedUpUpWeightValue +
                        readout.repeatedUpDownWeightValue +
                          readout.repeatedDownUpWeightValue +
                            readout.repeatedDownDownWeightValue = 1

def PhysicalZehVonNeumannPointerBlockAt
    (readout : PhysicalRelativeMeasurementReadout) : Prop :=
  readout.source = .zeh1970 ∧
    readout.derivation = .vonNeumannPointerBlockAndPhaseAveraging ∧
      readout.branch = .pointerCoefficientBlock ∧
        readout.model = physicalZehPointerMeasurementControlModel ∧
          readout.pointerDiagonalFirstCoefficientValue = 1 ∧
            readout.pointerDiagonalSecondCoefficientValue = 1 ∧
              readout.pointerOffDiagonalCoefficientValue = 0 ∧
                readout.firstCorrelatedPointerCoefficientValue =
                    readout.firstInputAmplitudeValue *
                      readout.pointerDiagonalFirstCoefficientValue ∧
                  readout.secondCorrelatedPointerCoefficientValue =
                    readout.secondInputAmplitudeValue *
                      readout.pointerDiagonalSecondCoefficientValue

def PhysicalZehDiagonalReducedDensityWithoutCollapseAt
    (readout : PhysicalRelativeMeasurementReadout) : Prop :=
  readout.source = .zeh1970 ∧
    readout.derivation = .vonNeumannPointerBlockAndPhaseAveraging ∧
      readout.branch = .diagonalReducedDensityWithoutCollapse ∧
        readout.model = physicalZehPointerMeasurementControlModel ∧
          readout.reducedFirstDiagonalWeightValue =
              Complex.normSq readout.firstInputAmplitudeValue ∧
            readout.reducedSecondDiagonalWeightValue =
                Complex.normSq readout.secondInputAmplitudeValue ∧
              readout.reducedInterbranchCoherenceValue = 0 ∧
                1 < readout.compatiblePreparationEnsembleCountValue ∧
                  readout.phaseAveragedDensitySelectsOutcome = false ∧
                    readout.globallySelectedUniqueOutcome = false

def PhysicalZehEnvironmentOverlapSuppressionAt
    (readout : PhysicalRelativeMeasurementReadout) : Prop :=
  readout.source = .zeh1970 ∧
    readout.derivation = .environmentCorrelatedReducedPointerState ∧
      readout.branch = .environmentOverlapSuppression ∧
        readout.model = physicalZehPointerMeasurementControlModel ∧
          0 < readout.globalInterbranchCoherenceValue ∧
            readout.reducedInterbranchCoherenceValue =
                readout.globalInterbranchCoherenceValue *
                  readout.environmentBranchOverlapValue ∧
              readout.environmentBranchOverlapValue = 0 ∧
                readout.globalUnitaryEvolutionRetained = true ∧
                  readout.exactEnvironmentalIrreversibilityProved = false

def PhysicalRovelliMeasurementCorrelationWithoutOutcomeKnowledgeAt
    (readout : PhysicalRelativeMeasurementReadout) : Prop :=
  readout.source = .rovelli1996 ∧
    readout.derivation = .observerRelativeCorrelationAndRecordComparison ∧
      readout.branch = .measurementKnownWithoutOutcomeKnowledge ∧
        readout.model = physicalRovelliRelativeMeasurementControlModel ∧
          readout.firstMatchedCorrelationEigenvalue = 1 ∧
            readout.secondMatchedCorrelationEigenvalue = 1 ∧
              readout.firstCrossedCorrelationEigenvalue = 0 ∧
                readout.secondCrossedCorrelationEigenvalue = 0 ∧
                  readout.correlationCheckEigenvalue = 1 ∧
                    readout.secondObserverKnowsMeasurementOccurred = true ∧
                      readout.secondObserverKnowsWhichOutcome = false ∧
                        readout.physicalRecordComparisonPerformed = false ∧
                          readout.observerMustBeConscious = false

def PhysicalRovelliPhysicalRecordComparisonAt
    (readout : PhysicalRelativeMeasurementReadout) : Prop :=
  readout.source = .rovelli1996 ∧
    readout.derivation = .observerRelativeCorrelationAndRecordComparison ∧
      readout.branch = .observerComparisonCreatesRecordAgreement ∧
        readout.model = physicalRovelliRelativeMeasurementControlModel ∧
          readout.physicalRecordComparisonPerformed = true ∧
            readout.comparisonRecordsAgree = true ∧
              readout.secondObserverKnowsWhichOutcome = true

def PhysicalRovelliInformationPostulatesWithoutReconstructionAt
    (readout : PhysicalRelativeMeasurementReadout) : Prop :=
  readout.source = .rovelli1996 ∧
    readout.derivation = .finiteRelevantInformationAndNewQuestions ∧
      readout.branch = .informationPostulatesWithoutReconstruction ∧
        readout.model = physicalRovelliRelativeMeasurementControlModel ∧
          0 < readout.maximumRelevantInformationBitsValue ∧
            readout.selectedHilbertDimensionValue ≤
                2 ^ readout.maximumRelevantInformationBitsValue ∧
              readout.questionStepValue < readout.nextQuestionIndexValue ∧
                readout.extraReconstructionAssumptionCountValue = 0 ∧
                  readout.quantumFormalismReconstructedFromTwoPostulates = false

def physicalEverettCalibratedRelativeStateReadout :
    PhysicalRelativeMeasurementReadout where
  source := .everett1957
  derivation := .calibratedUnitaryRelativeStateEvolution
  branch := .calibratedTwoBranchSuperposition
  model := physicalEverettRelativeMeasurementModel
  firstInputAmplitudeValue := (3 : Complex) / 5
  secondInputAmplitudeValue := (4 : Complex) / 5
  firstCorrelatedAmplitudeValue := (3 : Complex) / 5
  secondCorrelatedAmplitudeValue := (4 : Complex) / 5
  firstBranchWeightValue := 9 / 25
  secondBranchWeightValue := 16 / 25
  branchMeasureNormalizationValue := 1
  compositeBranchWeightValue := 1
  repeatedUpUpWeightValue := 81 / 625
  repeatedUpDownWeightValue := 144 / 625
  repeatedDownUpWeightValue := 144 / 625
  repeatedDownDownWeightValue := 256 / 625
  memorySequenceCountValue := 4
  pointerDiagonalFirstCoefficientValue := 1
  pointerDiagonalSecondCoefficientValue := 1
  pointerOffDiagonalCoefficientValue := 0
  firstCorrelatedPointerCoefficientValue := (3 : Complex) / 5
  secondCorrelatedPointerCoefficientValue := (4 : Complex) / 5
  globalInterbranchCoherenceValue := 12 / 25
  environmentBranchOverlapValue := 0
  reducedInterbranchCoherenceValue := 0
  reducedFirstDiagonalWeightValue := 9 / 25
  reducedSecondDiagonalWeightValue := 16 / 25
  compatiblePreparationEnsembleCountValue := 2
  firstMatchedCorrelationEigenvalue := 1
  secondMatchedCorrelationEigenvalue := 1
  firstCrossedCorrelationEigenvalue := 0
  secondCrossedCorrelationEigenvalue := 0
  correlationCheckEigenvalue := 1
  maximumRelevantInformationBitsValue := 1
  selectedHilbertDimensionValue := 2
  questionStepValue := 4
  nextQuestionIndexValue := 5
  extraReconstructionAssumptionCountValue := 0
  globallySelectedUniqueOutcome := false
  globalUnitaryEvolutionRetained := true
  observerRecordDefiniteWithinBranch := true
  phaseAveragedDensitySelectsOutcome := false
  exactEnvironmentalIrreversibilityProved := false
  secondObserverKnowsMeasurementOccurred := true
  secondObserverKnowsWhichOutcome := false
  physicalRecordComparisonPerformed := false
  comparisonRecordsAgree := false
  observerMustBeConscious := false
  quantumFormalismReconstructedFromTwoPostulates := false

def physicalEverettSquareAmplitudeReadout :=
  { physicalEverettCalibratedRelativeStateReadout with
    derivation := .orthogonalBranchMeasureAdditivity
    branch := .normalizedSquareAmplitudeWeights }

def physicalEverettMemoryTreeReadout :=
  { physicalEverettCalibratedRelativeStateReadout with
    derivation := .repeatedObservationMemoryTree
    branch := .repeatedMemoryBranchProducts }

def physicalZehPointerCoefficientReadout :=
  { physicalEverettCalibratedRelativeStateReadout with
    source := .zeh1970
    derivation := .vonNeumannPointerBlockAndPhaseAveraging
    branch := .pointerCoefficientBlock
    model := physicalZehPointerMeasurementControlModel }

def physicalZehPhaseAveragedDensityReadout :=
  { physicalZehPointerCoefficientReadout with
    branch := .diagonalReducedDensityWithoutCollapse }

def physicalZehEnvironmentalOverlapReadout :=
  { physicalZehPointerCoefficientReadout with
    derivation := .environmentCorrelatedReducedPointerState
    branch := .environmentOverlapSuppression }

def physicalRovelliPrecomparisonCorrelationReadout :=
  { physicalEverettCalibratedRelativeStateReadout with
    source := .rovelli1996
    derivation := .observerRelativeCorrelationAndRecordComparison
    branch := .measurementKnownWithoutOutcomeKnowledge
    model := physicalRovelliRelativeMeasurementControlModel }

def physicalRovelliComparedRecordsReadout :=
  { physicalRovelliPrecomparisonCorrelationReadout with
    branch := .observerComparisonCreatesRecordAgreement
    secondObserverKnowsWhichOutcome := true
    physicalRecordComparisonPerformed := true
    comparisonRecordsAgree := true }

def physicalRovelliInformationPostulateReadout :=
  { physicalRovelliPrecomparisonCorrelationReadout with
    derivation := .finiteRelevantInformationAndNewQuestions
    branch := .informationPostulatesWithoutReconstruction }

def physicalEverettMissingSecondBranchControl :=
  { physicalEverettCalibratedRelativeStateReadout with
    secondInputAmplitudeValue := 0 }

def physicalEverettUnsquaredBranchMeasureControl :=
  { physicalEverettSquareAmplitudeReadout with
    firstBranchWeightValue := 3 / 5 }

def physicalEverettMissingMemorySequenceControl :=
  { physicalEverettMemoryTreeReadout with
    memorySequenceCountValue := 3 }

def physicalEverettGlobalOutcomeSelectionControl :=
  { physicalEverettCalibratedRelativeStateReadout with
    globallySelectedUniqueOutcome := true }

def physicalZehOffDiagonalPointerBlockControl :=
  { physicalZehPointerCoefficientReadout with
    pointerOffDiagonalCoefficientValue := 1 }

def physicalZehDiagonalDensityDeclaredCollapseControl :=
  { physicalZehPhaseAveragedDensityReadout with
    phaseAveragedDensitySelectsOutcome := true }

def physicalZehErasedGlobalCoherenceControl :=
  { physicalZehEnvironmentalOverlapReadout with
    globalInterbranchCoherenceValue := 0 }

def physicalZehExactIrreversibilityControl :=
  { physicalZehEnvironmentalOverlapReadout with
    exactEnvironmentalIrreversibilityProved := true }

def physicalRovelliOutcomeKnownBeforeComparisonControl :=
  { physicalRovelliPrecomparisonCorrelationReadout with
    secondObserverKnowsWhichOutcome := true }

def physicalRovelliAgreementWithoutComparisonControl :=
  { physicalRovelliComparedRecordsReadout with
    physicalRecordComparisonPerformed := false }

def physicalRovelliConsciousnessRequirementControl :=
  { physicalRovelliPrecomparisonCorrelationReadout with
    observerMustBeConscious := true }

def physicalRovelliTwoPostulateReconstructionControl :=
  { physicalRovelliInformationPostulateReadout with
    quantumFormalismReconstructedFromTwoPostulates := true }

def physicalRelativeMeasurementPossibility :
    PossibilityStatusContext
      PhysicalRelativeMeasurementScopeClaim PhysicalRelativeMeasurementSource where
  consideredPossibleAt
    | .squareAmplitudeMeasureAloneProvesEveryProbabilityInterpretation,
        .everett1957 => True
    | _, _ => False

def physicalRelativeMeasurementEstablishment :
    EstablishmentStatusContext
      PhysicalRelativeMeasurementScopeClaim PhysicalRelativeMeasurementSource where
  establishedAt
    | .unitaryCalibrationRetainsBothObserverRecordBranches,
        .everett1957 => True
    | .branchMeasureRequiresAdditivityAndSquareAmplitude,
        .everett1957 => True
    | .repeatedObservationRetainsDistinctMemorySequences,
        .everett1957 => True
    | .diagonalReducedDensityDoesNotSelectAnOutcome, .zeh1970 => True
    | .environmentalDecorrelationIsNotLiteralGlobalCollapse,
        .zeh1970 => True
    | .aSecondObserverCanKnowMeasurementWithoutKnowingItsOutcome,
        .rovelli1996 => True
    | .observerAgreementRequiresASeparatePhysicalComparison,
        .rovelli1996 => True
    | .twoInformationPostulatesDoNotReconstructQuantumTheory,
        .rovelli1996 => True
    | _, _ => False

theorem physical_everett_linear_evolution_retains_two_relative_observer_records :
    PhysicalEverettCalibratedRelativeBranchesAt
        physicalEverettCalibratedRelativeStateReadout ∧
      physicalEverettCalibratedRelativeStateReadout.globallySelectedUniqueOutcome =
        false := by
  norm_num [PhysicalEverettCalibratedRelativeBranchesAt,
    physicalEverettCalibratedRelativeStateReadout]

theorem physical_everett_branch_measure_is_additive_and_square_amplitude :
    PhysicalEverettSquareAmplitudeMeasureAt physicalEverettSquareAmplitudeReadout ∧
      physicalEverettSquareAmplitudeReadout.firstBranchWeightValue = 9 / 25 ∧
        physicalEverettSquareAmplitudeReadout.secondBranchWeightValue = 16 / 25 := by
  norm_num [PhysicalEverettSquareAmplitudeMeasureAt,
    physicalEverettSquareAmplitudeReadout,
    physicalEverettCalibratedRelativeStateReadout,
    Complex.normSq_apply]
  change (1 : Real) = 1
  norm_num

theorem physical_everett_repeated_measurements_retain_four_memory_weights :
    PhysicalEverettRepeatedMemoryBranchProductsAt physicalEverettMemoryTreeReadout ∧
      physicalEverettMemoryTreeReadout.repeatedUpDownWeightValue = 144 / 625 := by
  norm_num [PhysicalEverettRepeatedMemoryBranchProductsAt,
    physicalEverettMemoryTreeReadout,
    physicalEverettCalibratedRelativeStateReadout]
  change (1 : Real) = 1
  norm_num

theorem physical_zeh_pointer_block_retains_both_correlated_coefficients :
    PhysicalZehVonNeumannPointerBlockAt physicalZehPointerCoefficientReadout ∧
      ¬PhysicalZehVonNeumannPointerBlockAt
        physicalZehOffDiagonalPointerBlockControl := by
  norm_num [PhysicalZehVonNeumannPointerBlockAt,
    physicalZehPointerCoefficientReadout,
    physicalZehOffDiagonalPointerBlockControl,
    physicalEverettCalibratedRelativeStateReadout]

theorem physical_zeh_diagonal_density_does_not_select_a_global_outcome :
    PhysicalZehDiagonalReducedDensityWithoutCollapseAt
        physicalZehPhaseAveragedDensityReadout ∧
      ¬PhysicalZehDiagonalReducedDensityWithoutCollapseAt
        physicalZehDiagonalDensityDeclaredCollapseControl := by
  norm_num [PhysicalZehDiagonalReducedDensityWithoutCollapseAt,
    physicalZehPhaseAveragedDensityReadout,
    physicalZehDiagonalDensityDeclaredCollapseControl,
    physicalZehPointerCoefficientReadout,
    physicalEverettCalibratedRelativeStateReadout,
    Complex.normSq_apply]

theorem physical_zeh_environment_suppresses_reduced_but_not_global_coherence :
    PhysicalZehEnvironmentOverlapSuppressionAt
        physicalZehEnvironmentalOverlapReadout ∧
      0 < physicalZehEnvironmentalOverlapReadout.globalInterbranchCoherenceValue := by
  norm_num [PhysicalZehEnvironmentOverlapSuppressionAt,
    physicalZehEnvironmentalOverlapReadout,
    physicalZehPointerCoefficientReadout,
    physicalEverettCalibratedRelativeStateReadout]

theorem physical_rovelli_correlation_detects_measurement_without_revealing_outcome :
    PhysicalRovelliMeasurementCorrelationWithoutOutcomeKnowledgeAt
        physicalRovelliPrecomparisonCorrelationReadout ∧
      physicalRovelliPrecomparisonCorrelationReadout.correlationCheckEigenvalue = 1 := by
  norm_num [PhysicalRovelliMeasurementCorrelationWithoutOutcomeKnowledgeAt,
    physicalRovelliPrecomparisonCorrelationReadout,
    physicalEverettCalibratedRelativeStateReadout]

theorem physical_rovelli_record_agreement_requires_an_actual_comparison :
    PhysicalRovelliPhysicalRecordComparisonAt
        physicalRovelliComparedRecordsReadout ∧
      ¬PhysicalRovelliPhysicalRecordComparisonAt
        physicalRovelliAgreementWithoutComparisonControl := by
  simp [PhysicalRovelliPhysicalRecordComparisonAt,
    physicalRovelliComparedRecordsReadout,
    physicalRovelliAgreementWithoutComparisonControl,
    physicalRovelliPrecomparisonCorrelationReadout,
    physicalEverettCalibratedRelativeStateReadout]

theorem physical_rovelli_information_postulates_do_not_complete_reconstruction :
    PhysicalRovelliInformationPostulatesWithoutReconstructionAt
        physicalRovelliInformationPostulateReadout ∧
      physicalRovelliInformationPostulateReadout.nextQuestionIndexValue = 5 := by
  norm_num [PhysicalRovelliInformationPostulatesWithoutReconstructionAt,
    physicalRovelliInformationPostulateReadout,
    physicalRovelliPrecomparisonCorrelationReadout,
    physicalEverettCalibratedRelativeStateReadout]

theorem relative_measurement_source_mutations_are_independently_falsifiable :
    ¬PhysicalEverettCalibratedRelativeBranchesAt
        physicalEverettMissingSecondBranchControl ∧
      ¬PhysicalEverettCalibratedRelativeBranchesAt
          physicalEverettGlobalOutcomeSelectionControl ∧
        ¬PhysicalEverettSquareAmplitudeMeasureAt
            physicalEverettUnsquaredBranchMeasureControl ∧
          ¬PhysicalEverettRepeatedMemoryBranchProductsAt
              physicalEverettMissingMemorySequenceControl ∧
            ¬PhysicalZehEnvironmentOverlapSuppressionAt
                physicalZehErasedGlobalCoherenceControl ∧
              ¬PhysicalZehEnvironmentOverlapSuppressionAt
                  physicalZehExactIrreversibilityControl ∧
                ¬PhysicalRovelliMeasurementCorrelationWithoutOutcomeKnowledgeAt
                    physicalRovelliOutcomeKnownBeforeComparisonControl ∧
                  ¬PhysicalRovelliMeasurementCorrelationWithoutOutcomeKnowledgeAt
                      physicalRovelliConsciousnessRequirementControl ∧
                    ¬PhysicalRovelliInformationPostulatesWithoutReconstructionAt
                      physicalRovelliTwoPostulateReconstructionControl := by
  norm_num [PhysicalEverettCalibratedRelativeBranchesAt,
    PhysicalEverettSquareAmplitudeMeasureAt,
    PhysicalEverettRepeatedMemoryBranchProductsAt,
    PhysicalZehEnvironmentOverlapSuppressionAt,
    PhysicalRovelliMeasurementCorrelationWithoutOutcomeKnowledgeAt,
    PhysicalRovelliInformationPostulatesWithoutReconstructionAt,
    physicalEverettMissingSecondBranchControl,
    physicalEverettGlobalOutcomeSelectionControl,
    physicalEverettUnsquaredBranchMeasureControl,
    physicalEverettMissingMemorySequenceControl,
    physicalZehErasedGlobalCoherenceControl,
    physicalZehExactIrreversibilityControl,
    physicalRovelliOutcomeKnownBeforeComparisonControl,
    physicalRovelliConsciousnessRequirementControl,
    physicalRovelliTwoPostulateReconstructionControl,
    physicalEverettSquareAmplitudeReadout,
    physicalEverettMemoryTreeReadout,
    physicalZehEnvironmentalOverlapReadout,
    physicalZehPointerCoefficientReadout,
    physicalRovelliInformationPostulateReadout,
    physicalRovelliPrecomparisonCorrelationReadout,
    physicalEverettCalibratedRelativeStateReadout,
    Complex.normSq_apply]

theorem relative_measurement_source_overclaims_remain_epistemically_unestablished :
    physicalRelativeMeasurementPossibility.consideredPossibleAt
        .squareAmplitudeMeasureAloneProvesEveryProbabilityInterpretation
          .everett1957 ∧
      ¬physicalRelativeMeasurementEstablishment.establishedAt
          .squareAmplitudeMeasureAloneProvesEveryProbabilityInterpretation
            .everett1957 ∧
        ¬physicalRelativeMeasurementEstablishment.establishedAt
            .universalWaveFunctionSelectsOneAbsoluteOutcome .everett1957 ∧
          ¬physicalRelativeMeasurementEstablishment.establishedAt
              .densityMatrixDiagonalityUniquelyDeterminesAnEnsemble
                .zeh1970 ∧
            ¬physicalRelativeMeasurementEstablishment.establishedAt
                .finiteEnvironmentSuppressionProvesExactIrreversibility
                  .zeh1970 ∧
              ¬physicalRelativeMeasurementEstablishment.establishedAt
                  .physicalObservationRequiresConsciousness .rovelli1996 ∧
                ¬physicalRelativeMeasurementEstablishment.establishedAt
                  .boundedInformationPostulatesAloneProveHilbertSpaceQuantumTheory
                    .rovelli1996 := by
  simp [physicalRelativeMeasurementPossibility,
    physicalRelativeMeasurementEstablishment]

theorem
    relative_measurement_sources_distinguish_everett_weights_zeh_density_and_rovelli_observers :
    PhysicalEverettCalibratedRelativeBranchesAt
        physicalEverettCalibratedRelativeStateReadout ∧
      PhysicalEverettSquareAmplitudeMeasureAt
          physicalEverettSquareAmplitudeReadout ∧
        PhysicalEverettRepeatedMemoryBranchProductsAt
            physicalEverettMemoryTreeReadout ∧
          PhysicalZehVonNeumannPointerBlockAt
              physicalZehPointerCoefficientReadout ∧
            PhysicalZehDiagonalReducedDensityWithoutCollapseAt
                physicalZehPhaseAveragedDensityReadout ∧
              PhysicalZehEnvironmentOverlapSuppressionAt
                  physicalZehEnvironmentalOverlapReadout ∧
                PhysicalRovelliMeasurementCorrelationWithoutOutcomeKnowledgeAt
                    physicalRovelliPrecomparisonCorrelationReadout ∧
                  PhysicalRovelliPhysicalRecordComparisonAt
                      physicalRovelliComparedRecordsReadout ∧
                    PhysicalRovelliInformationPostulatesWithoutReconstructionAt
                      physicalRovelliInformationPostulateReadout :=
  ⟨physical_everett_linear_evolution_retains_two_relative_observer_records.1,
    physical_everett_branch_measure_is_additive_and_square_amplitude.1,
    physical_everett_repeated_measurements_retain_four_memory_weights.1,
    physical_zeh_pointer_block_retains_both_correlated_coefficients.1,
    physical_zeh_diagonal_density_does_not_select_a_global_outcome.1,
    physical_zeh_environment_suppresses_reduced_but_not_global_coherence.1,
    physical_rovelli_correlation_detects_measurement_without_revealing_outcome.1,
    physical_rovelli_record_agreement_requires_an_actual_comparison.1,
    physical_rovelli_information_postulates_do_not_complete_reconstruction.1⟩

end

end Countermodels

end LinearRelativeStateMeasurementContext

/-!
Finite coefficient realization of Everett's equations (10)-(12) and
communication argument (pp. 461-462), and Rovelli's third-person correlation
and comparison (v1, pp. 17-19 and 33-35). The maps act on ready-apparatus
subspaces. Their realization by a physical interaction is a paper input;
no arbitrary-state cloning, collapse, or interpretation of branch weight is
inferred. Each instance belongs to one specified description.
-/
namespace CoherentRecordMeasurement

open PhysicsLogic.Philosophy.Measurement

variable {Outcome : Type*} [Fintype Outcome] [DecidableEq Outcome]

abbrev JointState (Outcome : Type*) := (Outcome × Outcome) -> Complex
abbrev ComparedState (Outcome : Type*) := (Outcome × Outcome × Outcome) -> Complex

def diagonalState (amplitude : Outcome -> Complex) : JointState Outcome :=
  fun pair => if pair.1 = pair.2 then amplitude pair.1 else 0

def communicatedState (state : JointState Outcome) : ComparedState Outcome :=
  fun triple => if triple.2.1 = triple.2.2 then state (triple.1, triple.2.1) else 0

def correlationProjector (state : JointState Outcome) : JointState Outcome :=
  fun pair => if pair.1 = pair.2 then state pair else 0

/-- An unnormalized relative component; its use as collapse is not implied. -/
def outcomeComponent (state : JointState Outcome) (outcome : Outcome) : JointState Outcome :=
  fun pair => if pair.1 = outcome then state pair else 0

def HasCertainCorrelation (state : JointState Outcome) : Prop :=
  (∃ pair, state pair ≠ 0) ∧ correlationProjector state = state

def HasCertainOutcome (state : JointState Outcome) (outcome : Outcome) : Prop :=
  (∃ pair, state pair ≠ 0) ∧ ∀ pair, state pair ≠ 0 -> pair.1 = outcome

def squaredNorm {Basis : Type*} [Fintype Basis] (state : Basis -> Complex) : Real :=
  ∑ basis, Complex.normSq (state basis)

theorem diagonal_state_preserves_squared_norm (amplitude : Outcome -> Complex) :
    squaredNorm (diagonalState amplitude) = squaredNorm amplitude := by
  simp [squaredNorm, diagonalState, Fintype.sum_prod_type, apply_ite]

theorem communication_preserves_squared_norm (state : JointState Outcome) :
    squaredNorm (communicatedState state) = squaredNorm state := by
  simp [squaredNorm, communicatedState, Fintype.sum_prod_type, apply_ite]

omit [Fintype Outcome] in
theorem correlation_projector_is_idempotent (state : JointState Outcome) :
    correlationProjector (correlationProjector state) = correlationProjector state := by
  ext pair
  by_cases equal : pair.1 = pair.2 <;> simp [correlationProjector, equal]

def recordingMap : (Outcome -> Complex) →ₗ[Complex] JointState Outcome where
  toFun := diagonalState
  map_add' := by intros; ext pair; by_cases h : pair.1 = pair.2 <;> simp [diagonalState, h]
  map_smul' := by intros; ext pair; by_cases h : pair.1 = pair.2 <;> simp [diagonalState, h]

def communicationMap : JointState Outcome →ₗ[Complex] ComparedState Outcome where
  toFun := communicatedState
  map_add' := by intros; ext triple; by_cases h : triple.2.1 = triple.2.2 <;> simp [communicatedState, h]
  map_smul' := by intros; ext triple; by_cases h : triple.2.1 = triple.2.2 <;> simp [communicatedState, h]

/-- Linear dynamics on initially ready apparatus and communication registers. -/
structure Process (Outcome : Type*) where
  inputAmplitude : Outcome -> Complex
  measurement : (Outcome -> Complex) →ₗ[Complex] JointState Outcome
  communication : JointState Outcome →ₗ[Complex] ComparedState Outcome

namespace Process

def measuredState (process : Process Outcome) : JointState Outcome :=
  process.measurement process.inputAmplitude

def comparedState (process : Process Outcome) : ComparedState Outcome :=
  process.communication process.measuredState

def NormalizedInput (process : Process Outcome) : Prop :=
  ∑ outcome, Complex.normSq (process.inputAmplitude outcome) = 1

def MeasurementCalibration (process : Process Outcome) : Prop :=
  ∀ outcome, process.measurement (Pi.single outcome 1) = Pi.single (outcome, outcome) 1

def CommunicationCalibration (process : Process Outcome) : Prop :=
  ∀ first second, process.communication (Pi.single (first, second) 1) =
    Pi.single (first, second, second) 1

def MeasurementInputs (process : Process Outcome) : Prop :=
  process.NormalizedInput ∧ process.MeasurementCalibration

def ComparisonInputs (process : Process Outcome) : Prop :=
  process.MeasurementInputs ∧ process.CommunicationCalibration

def toRecordAccessContext (process : Process Outcome) :
    RecordAccessContext (Outcome × Outcome × Outcome) Bool Outcome Outcome where
  admissible := fun configuration => process.comparedState configuration ≠ 0
  recordAt := fun observer configuration =>
    if observer then configuration.2.2 else configuration.2.1
  valueAt := Prod.fst

/-- One observer reads the pointer; the other reads only the match question M.
The two kinds of record are kept distinct, within the same description. -/
def toCorrelationAccessContext (process : Process Outcome) :
    RecordAccessContext (Outcome × Outcome) Bool (Bool ⊕ Outcome) Outcome where
  admissible := fun configuration => process.measuredState configuration ≠ 0
  recordAt := fun observer configuration =>
    if observer then Sum.inl (decide (configuration.1 = configuration.2))
      else Sum.inr configuration.2
  valueAt := Prod.fst

def HasCertainComparedOutcome (process : Process Outcome) (outcome : Outcome) : Prop :=
  (∃ configuration, process.comparedState configuration ≠ 0) ∧
    ∀ configuration, process.comparedState configuration ≠ 0 -> configuration.1 = outcome

def NonvacuousRecordComparisonAt (process : Process Outcome) : Prop :=
  process.toRecordAccessContext.NonvacuousRecordAgreementAt false true ∧
    ∀ configuration, process.comparedState configuration ≠ 0 ->
      process.toRecordAccessContext.RecordDeterminesValueAt true
        configuration.2.2 configuration.1

theorem calibration_derives_measured_coefficients (process : Process Outcome)
    (calibration : process.MeasurementCalibration) :
    process.measuredState = diagonalState process.inputAmplitude := by
  unfold measuredState
  conv_lhs => rw [pi_eq_sum_univ' process.inputAmplitude]
  rw [map_sum]
  simp only [map_smul]
  have calibrated : ∀ outcome, process.measurement (Pi.single outcome 1) =
      Pi.single (outcome, outcome) 1 := calibration
  simp_rw [calibrated]
  ext pair
  simp [diagonalState, Pi.single_apply, Prod.ext_iff, ite_and, eq_comm]

theorem calibration_derives_communicated_coefficients (process : Process Outcome)
    (calibration : process.CommunicationCalibration) (state : JointState Outcome) :
    process.communication state = communicatedState state := by
  conv_lhs => rw [pi_eq_sum_univ' state]
  rw [map_sum]
  simp_rw [map_smul]
  have calibrated : ∀ pair : Outcome × Outcome,
      process.communication (Pi.single pair 1) = Pi.single (pair.1, pair.2, pair.2) 1 :=
    fun pair => calibration pair.1 pair.2
  simp_rw [calibrated]
  ext triple
  simp [communicatedState, Pi.single_apply, Prod.ext_iff, Fintype.sum_prod_type,
    ite_and, Finset.sum_ite_irrel, eq_comm]

omit [Fintype Outcome] [DecidableEq Outcome] in
/-- The linear-map field commits to superposition, independently of calibration. -/
theorem measurement_preserves_superpositions (process : Process Outcome)
    (first second : Outcome -> Complex) (alpha beta : Complex) (pair : Outcome × Outcome) :
    process.measurement (fun outcome => alpha * first outcome + beta * second outcome) pair =
      alpha * process.measurement first pair + beta * process.measurement second pair := by
  change process.measurement (alpha • first + beta • second) pair = _
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/--
For the specified finite basis and ready apparatus, basis calibration is
equivalent to transporting every complex amplitude into its correlated pair.
This readback does not supply collapse or a probability interpretation.
-/
theorem measurement_calibration_iff_amplitude_transport (process : Process Outcome) :
    process.MeasurementCalibration ↔ ∀ amplitude : Outcome -> Complex,
      ∀ pair : Outcome × Outcome,
        process.measurement amplitude pair =
          if pair.1 = pair.2 then amplitude pair.1 else 0 := by
  constructor
  · intro calibrated amplitude pair
    have transported := ({ process with inputAmplitude := amplitude }).calibration_derives_measured_coefficients calibrated
    exact congrFun transported pair
  · intro transported outcome
    ext pair
    rw [transported]
    by_cases first : pair.1 = outcome <;> by_cases second : pair.2 = outcome <;>
      simp_all [Pi.single_apply, Prod.ext_iff, eq_comm]

theorem calibration_derives_compared_coefficients (process : Process Outcome)
    (calibration : process.MeasurementCalibration)
    (communication : process.CommunicationCalibration) :
    process.comparedState = communicatedState (diagonalState process.inputAmplitude) := by
  rw [comparedState, process.calibration_derives_communicated_coefficients communication,
    process.calibration_derives_measured_coefficients calibration]

theorem calibration_preserves_the_same_input_coefficients (process : Process Outcome)
    (measurement : process.MeasurementCalibration)
    (communication : process.CommunicationCalibration) (outcome : Outcome) :
    process.measuredState (outcome, outcome) = process.inputAmplitude outcome ∧
      process.comparedState (outcome, outcome, outcome) = process.inputAmplitude outcome := by
  rw [process.calibration_derives_measured_coefficients measurement,
    process.calibration_derives_compared_coefficients measurement communication]
  simp [diagonalState, communicatedState]

theorem calibration_preserves_normalization (process : Process Outcome)
    (inputs : process.ComparisonInputs) :
    squaredNorm process.measuredState = 1 ∧ squaredNorm process.comparedState = 1 := by
  rw [process.calibration_derives_measured_coefficients inputs.1.2,
    process.calibration_derives_compared_coefficients inputs.1.2 inputs.2,
    communication_preserves_squared_norm, diagonal_state_preserves_squared_norm]
  exact ⟨inputs.1.1, inputs.1.1⟩

omit [DecidableEq Outcome] in
theorem normalized_input_has_a_supported_alternative (process : Process Outcome)
    (normalized : process.NormalizedInput) : ∃ outcome, process.inputAmplitude outcome ≠ 0 := by
  by_contra none
  push_neg at none
  have zero : (∑ outcome, Complex.normSq (process.inputAmplitude outcome)) = 0 := by simp [none]
  have impossible : (0 : Real) = 1 := zero.symm.trans normalized
  norm_num at impossible

theorem measured_state_has_certain_correlation (process : Process Outcome)
    (inputs : process.MeasurementInputs) : HasCertainCorrelation process.measuredState := by
  rw [process.calibration_derives_measured_coefficients inputs.2]
  obtain ⟨outcome, supported⟩ := process.normalized_input_has_a_supported_alternative inputs.1
  refine ⟨⟨(outcome, outcome), by simpa [diagonalState] using supported⟩, ?_⟩
  ext pair
  by_cases equal : pair.1 = pair.2 <;> simp [correlationProjector, diagonalState, equal]

theorem two_supported_alternatives_exclude_certain_outcome (process : Process Outcome)
    (calibration : process.MeasurementCalibration) (first second : Outcome)
    (distinct : first ≠ second) (firstSupport : process.inputAmplitude first ≠ 0)
    (secondSupport : process.inputAmplitude second ≠ 0) :
    ∀ outcome, ¬HasCertainOutcome process.measuredState outcome := by
  intro outcome certain
  have firstMeasured : process.measuredState (first, first) ≠ 0 := by
    rw [process.calibration_derives_measured_coefficients calibration]
    simpa [diagonalState] using firstSupport
  have secondMeasured : process.measuredState (second, second) ≠ 0 := by
    rw [process.calibration_derives_measured_coefficients calibration]
    simpa [diagonalState] using secondSupport
  exact distinct ((certain.2 (first, first) firstMeasured).trans
    (certain.2 (second, second) secondMeasured).symm)

theorem two_supported_alternatives_exclude_certain_compared_outcome (process : Process Outcome)
    (measurement : process.MeasurementCalibration)
    (communication : process.CommunicationCalibration) (first second : Outcome)
    (distinct : first ≠ second) (firstSupport : process.inputAmplitude first ≠ 0)
    (secondSupport : process.inputAmplitude second ≠ 0) :
    ∀ outcome, ¬process.HasCertainComparedOutcome outcome := by
  intro outcome certain
  have firstCompared : process.comparedState (first, first, first) ≠ 0 := by
    rw [(process.calibration_preserves_the_same_input_coefficients measurement communication first).2]
    exact firstSupport
  have secondCompared : process.comparedState (second, second, second) ≠ 0 := by
    rw [(process.calibration_preserves_the_same_input_coefficients measurement communication second).2]
    exact secondSupport
  exact distinct ((certain.2 (first, first, first) firstCompared).trans
    (certain.2 (second, second, second) secondCompared).symm)

theorem correlation_record_does_not_determine_the_individual_value
    (process : Process Outcome) (calibration : process.MeasurementCalibration)
    (first second : Outcome) (distinct : first ≠ second)
    (firstSupport : process.inputAmplitude first ≠ 0)
    (secondSupport : process.inputAmplitude second ≠ 0) :
    ¬∃ value, process.toCorrelationAccessContext.RecordDeterminesValueAt true
      (Sum.inl true) value := by
  have support (outcome : Outcome) (nonzero : process.inputAmplitude outcome ≠ 0) :
      process.toCorrelationAccessContext.admissible (outcome, outcome) := by
    change process.measuredState (outcome, outcome) ≠ 0
    rw [process.calibration_derives_measured_coefficients calibration]
    simpa [diagonalState] using nonzero
  simpa [toCorrelationAccessContext] using
    process.toCorrelationAccessContext.ambiguous_record_does_not_determine_a_value
      true (first, first) (second, second) (support first firstSupport)
      (support second secondSupport) (by simp [toCorrelationAccessContext]) distinct

theorem pointer_record_determines_the_correlated_value
    (process : Process Outcome) (calibration : process.MeasurementCalibration)
    (outcome : Outcome) (nonzero : process.inputAmplitude outcome ≠ 0) :
    process.toCorrelationAccessContext.RecordDeterminesValueAt false (Sum.inr outcome) outcome := by
  have diagonal := process.calibration_derives_measured_coefficients calibration
  refine ⟨⟨(outcome, outcome), ?_, by simp [toCorrelationAccessContext]⟩, ?_⟩
  · change process.measuredState (outcome, outcome) ≠ 0
    simpa [diagonal, diagonalState] using nonzero
  · intro alternative compatible
    have reading : alternative.2 = outcome := by
      simpa [toCorrelationAccessContext] using compatible.2
    have support : process.measuredState alternative ≠ 0 := compatible.1
    rw [diagonal] at support
    have matching : alternative.1 = alternative.2 := by
      by_contra different
      exact support (by simp [diagonalState, different])
    exact matching.trans reading

private theorem measured_support_iff (process : Process Outcome)
    (calibration : process.MeasurementCalibration) (pair : Outcome × Outcome) :
    process.measuredState pair ≠ 0 ↔
      pair.1 = pair.2 ∧ process.inputAmplitude pair.1 ≠ 0 := by
  rw [process.calibration_derives_measured_coefficients calibration]
  by_cases matching : pair.1 = pair.2 <;> simp [diagonalState, matching]

/-- A pointer value is determined only for a supported record, not an empty fiber. -/
theorem pointer_record_determination_iff_supported_value
    (process : Process Outcome) (calibration : process.MeasurementCalibration)
    (recorded value : Outcome) :
    process.toCorrelationAccessContext.RecordDeterminesValueAt false (Sum.inr recorded) value ↔
      process.inputAmplitude recorded ≠ 0 ∧ value = recorded := by
  constructor
  · intro determines
    obtain ⟨pair, compatible⟩ := determines.1
    have support := (process.measured_support_iff calibration pair).mp compatible.1
    have reading : pair.2 = recorded := by
      simpa [toCorrelationAccessContext] using compatible.2
    have same : pair.1 = recorded := support.1.trans reading
    refine ⟨by simpa only [same] using support.2, ?_⟩
    exact (determines.2 pair compatible).symm.trans same
  · rintro ⟨supported, same⟩
    rw [same]
    exact process.pointer_record_determines_the_correlated_value calibration recorded supported

/--
A match-only record determines an individual value exactly when that value
is the sole supported alternative. This is information within the specified
state, not selection of a branch or a claim about conscious experience.
-/
theorem correlation_record_determination_iff_single_support
    (process : Process Outcome) (calibration : process.MeasurementCalibration)
    (value : Outcome) :
    process.toCorrelationAccessContext.RecordDeterminesValueAt true (Sum.inl true) value ↔
      process.inputAmplitude value ≠ 0 ∧
        ∀ alternative, process.inputAmplitude alternative ≠ 0 -> alternative = value := by
  constructor
  · intro determines
    obtain ⟨pair, compatible⟩ := determines.1
    have support := (process.measured_support_iff calibration pair).mp compatible.1
    have selected : pair.1 = value := determines.2 pair compatible
    refine ⟨by simpa only [selected] using support.2, ?_⟩
    intro alternative nonzero
    apply determines.2 (alternative, alternative)
    refine ⟨(process.measured_support_iff calibration _).mpr ⟨rfl, nonzero⟩, ?_⟩
    simp [toCorrelationAccessContext]
  · rintro ⟨supported, unique⟩
    refine ⟨⟨(value, value), ?_, ?_⟩, ?_⟩
    · exact (process.measured_support_iff calibration _).mpr ⟨rfl, supported⟩
    · simp [toCorrelationAccessContext]
    · intro pair compatible
      exact unique pair.1 ((process.measured_support_iff calibration pair).mp compatible.1).2

theorem selected_outcome_component_has_matching_pointer
    (process : Process Outcome) (calibration : process.MeasurementCalibration)
    (outcome : Outcome) (nonzero : process.inputAmplitude outcome ≠ 0) :
    (∃ pair, outcomeComponent process.measuredState outcome pair ≠ 0) ∧
      ∀ pair, outcomeComponent process.measuredState outcome pair ≠ 0 ->
        pair.1 = outcome ∧ pair.2 = outcome := by
  rw [process.calibration_derives_measured_coefficients calibration]
  refine ⟨⟨(outcome, outcome), ?_⟩, ?_⟩
  · simpa [outcomeComponent, diagonalState] using nonzero
  · intro pair supported
    unfold outcomeComponent diagonalState at supported
    split_ifs at supported with selected correlated
    · exact ⟨selected, correlated.symm.trans selected⟩
    · exact (supported rfl).elim
    · exact (supported rfl).elim

theorem supported_compared_records_match_the_system (process : Process Outcome)
    (measurement : process.MeasurementCalibration)
    (communication : process.CommunicationCalibration)
    (configuration : Outcome × Outcome × Outcome)
    (supported : process.comparedState configuration ≠ 0) :
    configuration.1 = configuration.2.1 ∧ configuration.2.1 = configuration.2.2 := by
  rw [process.calibration_derives_compared_coefficients measurement communication] at supported
  unfold communicatedState diagonalState at supported
  split_ifs at supported with recordsMatch systemMatch
  · exact ⟨systemMatch, recordsMatch⟩
  · exact (supported rfl).elim
  · exact (supported rfl).elim

theorem comparison_inputs_derive_nonvacuous_record_result (process : Process Outcome)
    (inputs : process.ComparisonInputs) : process.NonvacuousRecordComparisonAt := by
  obtain ⟨outcome, supported⟩ := process.normalized_input_has_a_supported_alternative inputs.1.1
  have comparedSupport : process.comparedState (outcome, outcome, outcome) ≠ 0 := by
    rw [process.calibration_derives_compared_coefficients inputs.1.2 inputs.2]
    simpa [communicatedState, diagonalState] using supported
  refine ⟨⟨by decide, ⟨(outcome, outcome, outcome), comparedSupport⟩, ?_⟩, ?_⟩
  · intro configuration realized
    exact (process.supported_compared_records_match_the_system inputs.1.2 inputs.2
      configuration realized).2
  · intro configuration realized
    exact process.toRecordAccessContext.calibrated_decoder_determines_record_value true id
      (fun alternative support =>
        ((process.supported_compared_records_match_the_system inputs.1.2 inputs.2
          alternative support).1.trans
            (process.supported_compared_records_match_the_system inputs.1.2 inputs.2
              alternative support).2).symm) configuration realized

end Process

omit [Fintype Outcome] in
theorem recording_map_is_calibrated (outcome : Outcome) :
    recordingMap (Pi.single outcome 1) = Pi.single (outcome, outcome) 1 := by
  ext pair
  by_cases first : pair.1 = outcome <;> by_cases second : pair.2 = outcome <;>
    simp_all [recordingMap, diagonalState, Pi.single_apply, Prod.ext_iff, eq_comm]

omit [Fintype Outcome] in
theorem communication_map_is_calibrated (first second : Outcome) :
    communicationMap (Pi.single (first, second) 1) = Pi.single (first, second, second) 1 := by
  ext triple
  by_cases system : triple.1 = first <;> by_cases record : triple.2.1 = second <;>
    by_cases copied : triple.2.2 = second <;>
      simp_all [communicationMap, communicatedState, Pi.single_apply, Prod.ext_iff, eq_comm]

end CoherentRecordMeasurement

end PhysicsLogic.Framework
