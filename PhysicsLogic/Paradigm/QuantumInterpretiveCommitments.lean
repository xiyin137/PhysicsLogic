import PhysicsLogic.Philosophy.DescriptiveCompleteness
import PhysicsLogic.Philosophy.Observer
import PhysicsLogic.Philosophy.Representation

/-!
# Quantum Interpretive Commitments

This module gives four logically independent, paper-supported contracts:

* supplemented deterministic completion;
* universal linear relative-state dynamics;
* objective stochastic localization;
* relational state assignment.

The contracts deliberately do not share a master registry.  A paper using one
commitment therefore supplies only the relations that commitment consumes.
Cross-commitment comparison requires an explicit bridge identifying the
relevant semantics.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.QuantumInterpretiveCommitments

open PhysicsLogic.Philosophy.DescriptiveCompleteness
open PhysicsLogic.Philosophy.Observer
open PhysicsLogic.Philosophy.Representation

universe uDescription uState uSupplement uDynamics uSystem uBranch uRecord
  uObservable uValue uRegime

/-! ## Supplemented deterministic completion -/

structure SupplementedCompletionContext
    (Description : Type uDescription) (State : Type uState)
    (Supplement : Type uSupplement) (Dynamics : Type uDynamics)
    (System : Type uSystem) (Observable : Type uObservable)
    (Value : Type uValue) (Regime : Type uRegime) where
  completeness : CompletenessContext Description State Regime
  predictions : PredictionContext Description Regime Observable Value
  extendsWith : Description → Supplement → Description → Prop
  physicalSystem : System → Prop
  governs : Dynamics → System → Regime → Prop
  deterministicEvolution : Dynamics → Regime → Prop

variable
  {Description : Type uDescription} {State : Type uState}
  {Supplement : Type uSupplement} {Dynamics : Type uDynamics}
  {System : Type uSystem} {Branch : Type uBranch} {Record : Type uRecord}
  {Observable : Type uObservable} {Value : Type uValue}
  {Regime : Type uRegime}

namespace SupplementedCompletionContext

def UniversalDynamicsAt
    (context :
      SupplementedCompletionContext Description State Supplement Dynamics
        System Observable Value Regime)
    (dynamics : Dynamics) (regime : Regime) : Prop :=
  ∀ system,
    context.physicalSystem system → context.governs dynamics system regime

def PhysicalSystemScopeInhabited
    (context :
      SupplementedCompletionContext Description State Supplement Dynamics
        System Observable Value Regime) : Prop :=
  ∃ system, context.physicalSystem system

/-- Universal completion clauses, possibly vacuous over physical systems. -/
def SupplementedDeterministicCompletionLawAt
    (context :
      SupplementedCompletionContext Description State Supplement Dynamics
        System Observable Value Regime)
    (base completed : Description) (supplement : Supplement)
    (dynamics : Dynamics) (regime : Regime)
    (sector : Observable → Prop) : Prop :=
  context.completeness.IncompleteAt base regime ∧
    context.extendsWith base supplement completed ∧
    context.completeness.CompleteAt completed regime ∧
    context.deterministicEvolution dynamics regime ∧
    context.UniversalDynamicsAt dynamics regime ∧
    context.predictions.EmpiricallyEquivalent
      base completed regime sector

/-- A completion whose deterministic dynamics governs an actual system. -/
def SupplementedDeterministicCompletionAt
    (context :
      SupplementedCompletionContext Description State Supplement Dynamics
        System Observable Value Regime)
    (base completed : Description) (supplement : Supplement)
    (dynamics : Dynamics) (regime : Regime)
    (sector : Observable → Prop) : Prop :=
  context.SupplementedDeterministicCompletionLawAt
      base completed supplement dynamics regime sector ∧
    context.PhysicalSystemScopeInhabited

end SupplementedCompletionContext

theorem supplemented_deterministic_completion_has_governed_physical_system
    (context :
      SupplementedCompletionContext Description State Supplement Dynamics
        System Observable Value Regime)
    (base completed : Description) (supplement : Supplement)
    (dynamics : Dynamics) (regime : Regime)
    (sector : Observable → Prop)
    (completion :
      context.SupplementedDeterministicCompletionAt
        base completed supplement dynamics regime sector) :
    ∃ system,
      context.physicalSystem system ∧ context.governs dynamics system regime := by
  rcases completion.2 with ⟨system, physical⟩
  exact ⟨system, physical, completion.1.2.2.2.2.1 system physical⟩

theorem supplemented_completion_separates_base_and_completed_descriptions
    (context :
      SupplementedCompletionContext Description State Supplement Dynamics
        System Observable Value Regime)
    (base completed : Description) (supplement : Supplement)
    (dynamics : Dynamics) (regime : Regime)
    (sector : Observable → Prop)
    (completion :
      context.SupplementedDeterministicCompletionAt
        base completed supplement dynamics regime sector) :
    ¬context.completeness.CompleteAt base regime ∧
      context.completeness.CompleteAt completed regime :=
  ⟨incompleteness_excludes_completeness
      context.completeness base regime completion.1.1,
    completion.1.2.2.1⟩

/-! ## Universal linear relative-state dynamics -/

structure LinearRelativeStateContext
    (Description : Type uDescription) (State : Type uState)
    (Dynamics : Type uDynamics) (System : Type uSystem)
    (Branch : Type uBranch) (Record : Type uRecord)
    (Regime : Type uRegime) where
  completeness : CompletenessContext Description State Regime
  physicalSystem : System → Prop
  observerSystem : System → Prop
  governs : Dynamics → System → Regime → Prop
  linearEvolution : Dynamics → Regime → Prop
  fundamentalCollapse : Dynamics → Regime → Prop
  branchComponent : Branch → Description → Regime → Prop
  branchRetained : Branch → Description → Regime → Prop
  systemInBranch : System → Branch → Description → Regime → Prop
  recordInBranch : Record → Branch → Description → Regime → Prop
  recordDefiniteFor : Record → System → Regime → Prop

namespace LinearRelativeStateContext

def UniversalDynamicsAt
    (context :
      LinearRelativeStateContext Description State Dynamics System Branch
        Record Regime)
    (dynamics : Dynamics) (regime : Regime) : Prop :=
  ∀ system,
    context.physicalSystem system → context.governs dynamics system regime

def AllBranchesRetainedAt
    (context :
      LinearRelativeStateContext Description State Dynamics System Branch
        Record Regime)
    (description : Description) (regime : Regime) : Prop :=
  ∀ branch,
    context.branchComponent branch description regime →
      context.branchRetained branch description regime

def BranchRelativeDefinitenessAt
    (context :
      LinearRelativeStateContext Description State Dynamics System Branch
        Record Regime)
    (description : Description) (regime : Regime) : Prop :=
  ∀ branch,
    context.branchComponent branch description regime →
      ∃ observer record,
        context.observerSystem observer ∧
          context.physicalSystem observer ∧
          context.systemInBranch observer branch description regime ∧
          context.recordInBranch record branch description regime ∧
          context.recordDefiniteFor record observer regime

def PhysicalSystemScopeInhabited
    (context :
      LinearRelativeStateContext Description State Dynamics System Branch
        Record Regime) : Prop :=
  ∃ system, context.physicalSystem system

def BranchComponentScopeInhabitedAt
    (context :
      LinearRelativeStateContext Description State Dynamics System Branch
        Record Regime)
    (description : Description) (regime : Regime) : Prop :=
  ∃ branch, context.branchComponent branch description regime

def UniversalLinearRelativeStateScopeInhabitedAt
    (context :
      LinearRelativeStateContext Description State Dynamics System Branch
        Record Regime)
    (description : Description) (regime : Regime) : Prop :=
  context.PhysicalSystemScopeInhabited ∧
    context.BranchComponentScopeInhabitedAt description regime

/-- Universal clauses, possibly vacuous over systems or branches. -/
def UniversalLinearRelativeStateLawAt
    (context :
      LinearRelativeStateContext Description State Dynamics System Branch
        Record Regime)
    (description : Description) (dynamics : Dynamics)
    (regime : Regime) : Prop :=
  context.completeness.CompleteAt description regime ∧
    context.linearEvolution dynamics regime ∧
    context.UniversalDynamicsAt dynamics regime ∧
    ¬context.fundamentalCollapse dynamics regime ∧
    context.AllBranchesRetainedAt description regime ∧
    context.BranchRelativeDefinitenessAt description regime

/-- A universal linear commitment with an actual system and branch. -/
def UniversalLinearRelativeStateAt
    (context :
      LinearRelativeStateContext Description State Dynamics System Branch
        Record Regime)
    (description : Description) (dynamics : Dynamics)
    (regime : Regime) : Prop :=
  context.UniversalLinearRelativeStateLawAt description dynamics regime ∧
    context.UniversalLinearRelativeStateScopeInhabitedAt description regime

end LinearRelativeStateContext

theorem universal_linear_relative_state_has_governed_physical_system
    (context :
      LinearRelativeStateContext Description State Dynamics System Branch
        Record Regime)
    (description : Description) (dynamics : Dynamics) (regime : Regime)
    (commitment :
      context.UniversalLinearRelativeStateAt description dynamics regime) :
    ∃ system,
      context.physicalSystem system ∧ context.governs dynamics system regime := by
  rcases commitment.2.1 with ⟨system, physical⟩
  exact ⟨system, physical, commitment.1.2.2.1 system physical⟩

theorem universal_linear_relative_state_has_retained_branch_record
    (context :
      LinearRelativeStateContext Description State Dynamics System Branch
        Record Regime)
    (description : Description) (dynamics : Dynamics) (regime : Regime)
    (commitment :
      context.UniversalLinearRelativeStateAt description dynamics regime) :
    ∃ branch observer record,
      context.branchComponent branch description regime ∧
        context.branchRetained branch description regime ∧
        context.observerSystem observer ∧
        context.physicalSystem observer ∧
        context.systemInBranch observer branch description regime ∧
        context.recordInBranch record branch description regime ∧
        context.recordDefiniteFor record observer regime := by
  rcases commitment.2.2 with ⟨branch, component⟩
  have retained := commitment.1.2.2.2.2.1 branch component
  rcases commitment.1.2.2.2.2.2 branch component with
    ⟨observer, record, observerRole, physical, inBranch, recordInBranch,
      definite⟩
  exact
    ⟨branch, observer, record, component, retained, observerRole, physical,
      inBranch, recordInBranch, definite⟩

/-! ## Objective stochastic localization -/

structure ObjectiveLocalizationContext
    (Description : Type uDescription) (State : Type uState)
    (Dynamics : Type uDynamics) (System : Type uSystem)
    (Record : Type uRecord) (Observable : Type uObservable)
    (Value : Type uValue) (Regime : Type uRegime) where
  completeness : CompletenessContext Description State Regime
  predictions : PredictionContext Description Regime Observable Value
  physicalSystem : System → Prop
  governs : Dynamics → System → Regime → Prop
  stochasticEvolution : Dynamics → Regime → Prop
  fundamentalCollapse : Dynamics → Regime → Prop
  spontaneouslyLocalizes : Dynamics → Regime → Prop
  macroscopicRecord : Record → Prop
  recordMadeDefiniteBy : Dynamics → Record → Regime → Prop

namespace ObjectiveLocalizationContext

def UniversalDynamicsAt
    (context :
      ObjectiveLocalizationContext Description State Dynamics System Record
        Observable Value Regime)
    (dynamics : Dynamics) (regime : Regime) : Prop :=
  ∀ system,
    context.physicalSystem system → context.governs dynamics system regime

def MacroscopicDefinitenessAt
    (context :
      ObjectiveLocalizationContext Description State Dynamics System Record
        Observable Value Regime)
    (dynamics : Dynamics) (regime : Regime) : Prop :=
  ∀ record,
    context.macroscopicRecord record →
      context.recordMadeDefiniteBy dynamics record regime

def PhysicalSystemScopeInhabited
    (context :
      ObjectiveLocalizationContext Description State Dynamics System Record
        Observable Value Regime) : Prop :=
  ∃ system, context.physicalSystem system

def MacroscopicRecordScopeInhabited
    (context :
      ObjectiveLocalizationContext Description State Dynamics System Record
        Observable Value Regime) : Prop :=
  ∃ record, context.macroscopicRecord record

def ObjectiveStochasticLocalizationScopeInhabited
    (context :
      ObjectiveLocalizationContext Description State Dynamics System Record
        Observable Value Regime) : Prop :=
  context.PhysicalSystemScopeInhabited ∧
    context.MacroscopicRecordScopeInhabited

/-- Universal localization clauses, possibly vacuous over systems or records. -/
def ObjectiveStochasticLocalizationLawAt
    (context :
      ObjectiveLocalizationContext Description State Dynamics System Record
        Observable Value Regime)
    (description standardDescription : Description)
    (dynamics : Dynamics) (regime : Regime)
    (microscopicSector : Observable → Prop) : Prop :=
  context.completeness.CompleteAt description regime ∧
    context.stochasticEvolution dynamics regime ∧
    context.fundamentalCollapse dynamics regime ∧
    context.spontaneouslyLocalizes dynamics regime ∧
    context.UniversalDynamicsAt dynamics regime ∧
    context.MacroscopicDefinitenessAt dynamics regime ∧
    context.predictions.EmpiricallyEquivalent
      description standardDescription regime microscopicSector

/-- A localization commitment with an actual system and macroscopic record. -/
def ObjectiveStochasticLocalizationAt
    (context :
      ObjectiveLocalizationContext Description State Dynamics System Record
        Observable Value Regime)
    (description standardDescription : Description)
    (dynamics : Dynamics) (regime : Regime)
    (microscopicSector : Observable → Prop) : Prop :=
  context.ObjectiveStochasticLocalizationLawAt
      description standardDescription dynamics regime microscopicSector ∧
    context.ObjectiveStochasticLocalizationScopeInhabited

end ObjectiveLocalizationContext

theorem objective_stochastic_localization_has_governed_physical_system
    (context :
      ObjectiveLocalizationContext Description State Dynamics System Record
        Observable Value Regime)
    (description standardDescription : Description)
    (dynamics : Dynamics) (regime : Regime)
    (microscopicSector : Observable → Prop)
    (localization :
      context.ObjectiveStochasticLocalizationAt
        description standardDescription dynamics regime microscopicSector) :
    ∃ system,
      context.physicalSystem system ∧ context.governs dynamics system regime := by
  rcases localization.2.1 with ⟨system, physical⟩
  exact ⟨system, physical, localization.1.2.2.2.2.1 system physical⟩

theorem objective_stochastic_localization_has_definite_macroscopic_record
    (context :
      ObjectiveLocalizationContext Description State Dynamics System Record
        Observable Value Regime)
    (description standardDescription : Description)
    (dynamics : Dynamics) (regime : Regime)
    (microscopicSector : Observable → Prop)
    (localization :
      context.ObjectiveStochasticLocalizationAt
        description standardDescription dynamics regime microscopicSector) :
    ∃ record,
      context.macroscopicRecord record ∧
        context.recordMadeDefiniteBy dynamics record regime := by
  rcases localization.2.2 with ⟨record, macroscopic⟩
  exact
    ⟨record, macroscopic,
      localization.1.2.2.2.2.2.1 record macroscopic⟩

/-! ## Relational state assignment -/

structure RelationalAssignmentContext
    (Description : Type uDescription) (State : Type uState)
    (Dynamics : Type uDynamics) (System : Type uSystem)
    (Regime : Type uRegime) where
  completeness : CompletenessContext Description State Regime
  physicalSystem : System → Prop
  observerSystem : System → Prop
  consciousSystem : System → Prop
  governs : Dynamics → System → Regime → Prop
  stateAssignedRelativeTo :
    Description → State → System → System → Regime → Prop
  stateAssignedAbsolutely :
    Description → State → System → Regime → Prop

namespace RelationalAssignmentContext

def toObserverRoleContext
    (context :
      RelationalAssignmentContext Description State Dynamics System Regime) :
    ObserverRoleContext System Unit where
  physicalSystemAt := fun system _ => context.physicalSystem system
  observerSystemAt := fun system _ => context.observerSystem system
  consciousSystemAt := fun system _ => context.consciousSystem system

def UniversalDynamicsAt
    (context :
      RelationalAssignmentContext Description State Dynamics System Regime)
    (dynamics : Dynamics) (regime : Regime) : Prop :=
  ∀ system,
    context.physicalSystem system → context.governs dynamics system regime

def AllObserversPhysical
    (context :
      RelationalAssignmentContext Description State Dynamics System Regime) :
    Prop :=
  context.toObserverRoleContext.AllObserversPhysicalAt ()

def NonvacuousAllObserversPhysical
    (context :
      RelationalAssignmentContext Description State Dynamics System Regime) :
    Prop :=
  context.toObserverRoleContext.NonvacuousAllObserversPhysicalAt ()

def HasNonconsciousObserver
    (context :
      RelationalAssignmentContext Description State Dynamics System Regime) :
    Prop :=
  context.toObserverRoleContext.HasNonconsciousObserverAt ()

def AllAssignmentsRelativeAt
    (context :
      RelationalAssignmentContext Description State Dynamics System Regime)
    (description : Description) (regime : Regime) : Prop :=
  ∀ state target,
    context.completeness.representedBy description state regime →
      context.physicalSystem target →
        ∃ reference,
          context.observerSystem reference ∧
          context.physicalSystem reference ∧
          context.stateAssignedRelativeTo
            description state target reference regime

def NoAbsoluteAssignmentAt
    (context :
      RelationalAssignmentContext Description State Dynamics System Regime)
    (description : Description) (regime : Regime) : Prop :=
  ∀ state target,
    context.completeness.representedBy description state regime →
      context.physicalSystem target →
        ¬context.stateAssignedAbsolutely description state target regime

/-- Universal relational-assignment clauses, possibly vacuous over scope. -/
def RelationalStateAssignmentLawAt
    (context :
      RelationalAssignmentContext Description State Dynamics System Regime)
    (description : Description) (dynamics : Dynamics)
    (regime : Regime) : Prop :=
  context.UniversalDynamicsAt dynamics regime ∧
    context.AllObserversPhysical ∧
    context.AllAssignmentsRelativeAt description regime ∧
    context.NoAbsoluteAssignmentAt description regime

/-- A relational assignment with represented state and physical observer scope. -/
def RelationalStateAssignmentAt
    (context :
      RelationalAssignmentContext Description State Dynamics System Regime)
    (description : Description) (dynamics : Dynamics)
    (regime : Regime) : Prop :=
  context.completeness.CompleteAt description regime ∧
    context.HasNonconsciousObserver ∧
    context.RelationalStateAssignmentLawAt description dynamics regime

end RelationalAssignmentContext

theorem relational_state_assignment_has_nonvacuous_physical_observer_scope
    (context :
      RelationalAssignmentContext Description State Dynamics System Regime)
    (description : Description) (dynamics : Dynamics) (regime : Regime)
    (relational :
      context.RelationalStateAssignmentAt description dynamics regime) :
    context.NonvacuousAllObserversPhysical :=
  all_observers_physical_with_nonconscious_witness_is_nonvacuous
    context.toObserverRoleContext () relational.2.2.2.1 relational.2.1

theorem relational_state_assignment_has_physical_relational_instance
    (context :
      RelationalAssignmentContext Description State Dynamics System Regime)
    (description : Description) (dynamics : Dynamics) (regime : Regime)
    (relational :
      context.RelationalStateAssignmentAt description dynamics regime) :
    ∃ state target reference,
      context.completeness.physicallyAdmissible state regime ∧
        context.completeness.representedBy description state regime ∧
        context.observerSystem target ∧
        context.physicalSystem target ∧
        ¬context.consciousSystem target ∧
        context.governs dynamics target regime ∧
        context.observerSystem reference ∧
        context.physicalSystem reference ∧
        context.stateAssignedRelativeTo
          description state target reference regime ∧
        ¬context.stateAssignedAbsolutely description state target regime := by
  rcases relational.1.1 with ⟨state, admissible⟩
  have represented := relational.1.2 state admissible
  rcases relational.2.1 with
    ⟨target, observerRole, _physicalWitness, notConscious⟩
  have physical := relational.2.2.2.1 target observerRole
  have governed := relational.2.2.1 target physical
  rcases relational.2.2.2.2.1 state target represented physical with
    ⟨reference, referenceRole, referencePhysical, relative⟩
  have notAbsolute :=
    relational.2.2.2.2.2 state target represented physical
  exact
    ⟨state, target, reference, admissible, represented, observerRole,
      physical, notConscious, governed, referenceRole, referencePhysical,
      relative, notAbsolute⟩

theorem relational_assignment_uses_physical_not_necessarily_conscious_observers
    (context :
      RelationalAssignmentContext Description State Dynamics System Regime)
    (description : Description) (dynamics : Dynamics) (regime : Regime)
    (relational :
      context.RelationalStateAssignmentAt description dynamics regime) :
    ∃ observer,
      context.observerSystem observer ∧
        context.physicalSystem observer ∧
        ¬context.consciousSystem observer :=
  relational.2.1

/-!
Cross-commitment incompatibility is meaningful only after the two contexts'
collapse predicates are explicitly identified for the selected dynamics and
regime.
-/
def CollapseSemanticsAgreeAt
    (linear :
      LinearRelativeStateContext Description State Dynamics System Branch
        Record Regime)
    (localization :
      ObjectiveLocalizationContext Description State Dynamics System Record
        Observable Value Regime)
    (dynamics : Dynamics) (regime : Regime) : Prop :=
  linear.fundamentalCollapse dynamics regime ↔
    localization.fundamentalCollapse dynamics regime

theorem universal_linear_and_objective_collapse_are_incompatible
    (linear :
      LinearRelativeStateContext Description State Dynamics System Branch
        Record Regime)
    (localization :
      ObjectiveLocalizationContext Description State Dynamics System Record
        Observable Value Regime)
    (linearDescription collapseDescription standardDescription : Description)
    (dynamics : Dynamics) (regime : Regime)
    (microscopicSector : Observable → Prop)
    (sameCollapse :
      CollapseSemanticsAgreeAt linear localization dynamics regime)
    (linearCommitment :
      linear.UniversalLinearRelativeStateAt
        linearDescription dynamics regime)
    (collapseCommitment :
      localization.ObjectiveStochasticLocalizationAt
        collapseDescription standardDescription dynamics regime
          microscopicSector) :
    False :=
  linearCommitment.1.2.2.2.1
    (sameCollapse.mpr collapseCommitment.1.2.2.1)

namespace Countermodels

inductive TestDescription where
  | baseline
  | completion
  | universal
  | collapse
  | relational
  | control
deriving DecidableEq

inductive TestState where
  | low
  | high
  | control
deriving DecidableEq

inductive TestSupplement where
  | hiddenVariables
  | control
deriving DecidableEq

inductive TestDynamics where
  | hidden
  | unitary
  | localization
  | control
deriving DecidableEq

inductive TestSystem where
  | target
  | observer
  | control
  | excluded
deriving DecidableEq

inductive TestBranch where
  | left
  | right
  | control
deriving DecidableEq

inductive TestRecord where
  | left
  | right
  | control
  | unrecorded
deriving DecidableEq

inductive TestObservable where
  | spin
  | position
  | control
deriving DecidableEq

inductive TestValue where
  | up
  | down
  | control
deriving DecidableEq

inductive TestRegime where
  | selected
  | control
deriving DecidableEq

def isPhysicalSystem : TestSystem -> Prop
  | .target => True
  | .observer => True
  | .control => True
  | .excluded => False

def selectedObservable (observable : TestObservable) : Prop :=
  observable = .spin ∨ observable = .position

def controlObservable (observable : TestObservable) : Prop :=
  observable = .control

def testCompleteness :
    CompletenessContext TestDescription TestState TestRegime where
  physicallyAdmissible
    | .low, .selected => True
    | .high, .selected => True
    | .control, .control => True
    | _, _ => False
  representedBy description state regime :=
    match state, regime with
    | .low, .selected => True
    | .high, .selected => description ≠ .baseline
    | .control, .control => description = .control
    | _, _ => False

def testPredictions :
    PredictionContext TestDescription TestRegime TestObservable TestValue where
  observableIn
    | .spin, .selected => True
    | .position, .selected => True
    | .control, .control => True
    | _, _ => False
  predicts
    | _, .spin, .up => True
    | _, .position, .down => True
    | .control, .control, .control => True
    | _, _, _ => False

theorem baseline_is_incomplete :
    testCompleteness.IncompleteAt .baseline .selected := by
  refine ⟨.high, trivial, ?_⟩
  simp [testCompleteness]

theorem all_nonbaseline_descriptions_are_complete
    (description : TestDescription)
    (notBaseline : description ≠ .baseline) :
    testCompleteness.CompleteAt description .selected := by
  constructor
  · exact ⟨.low, trivial⟩
  · intro state admissible
    cases state <;> simp_all [testCompleteness]

theorem all_test_descriptions_are_empirically_equivalent
    (left right : TestDescription) :
    testPredictions.EmpiricallyEquivalent
      left right .selected selectedObservable := by
  refine ⟨⟨.spin, .up, Or.inl rfl, trivial, trivial, trivial⟩, ?_⟩
  intro observable selected observableIn value
  cases observable <;> cases value <;>
    simp_all [testPredictions, selectedObservable]

def supplementedContext :
    SupplementedCompletionContext
      TestDescription TestState TestSupplement TestDynamics TestSystem
        TestObservable TestValue TestRegime where
  completeness := testCompleteness
  predictions := testPredictions
  extendsWith
    | .baseline, .hiddenVariables, .completion => True
    | .control, .control, .control => True
    | _, _, _ => False
  physicalSystem := isPhysicalSystem
  governs
    | .hidden, .target, .selected => True
    | .hidden, .observer, .selected => True
    | .hidden, .control, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  deterministicEvolution
    | .hidden, .selected => True
    | .control, .control => True
    | _, _ => False

def linearContext :
    LinearRelativeStateContext
      TestDescription TestState TestDynamics TestSystem TestBranch TestRecord
        TestRegime where
  completeness := testCompleteness
  physicalSystem := isPhysicalSystem
  observerSystem
    | .observer => True
    | .control => True
    | _ => False
  governs
    | .unitary, .target, .selected => True
    | .unitary, .observer, .selected => True
    | .unitary, .control, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  linearEvolution
    | .unitary, .selected => True
    | .control, .control => True
    | _, _ => False
  fundamentalCollapse
    | .localization, .selected => True
    | _, _ => False
  branchComponent
    | .left, .universal, .selected => True
    | .right, .universal, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  branchRetained
    | .left, .universal, .selected => True
    | .right, .universal, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  systemInBranch
    | .observer, .left, .universal, .selected => True
    | .observer, .right, .universal, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  recordInBranch
    | .left, .left, .universal, .selected => True
    | .right, .right, .universal, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  recordDefiniteFor
    | .left, .observer, .selected => True
    | .right, .observer, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False

def localizationContext :
    ObjectiveLocalizationContext
      TestDescription TestState TestDynamics TestSystem TestRecord
        TestObservable TestValue TestRegime where
  completeness := testCompleteness
  predictions := testPredictions
  physicalSystem := isPhysicalSystem
  governs
    | .localization, .target, .selected => True
    | .localization, .observer, .selected => True
    | .localization, .control, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  stochasticEvolution
    | .localization, .selected => True
    | .control, .control => True
    | _, _ => False
  fundamentalCollapse
    | .localization, .selected => True
    | .control, .control => True
    | _, _ => False
  spontaneouslyLocalizes
    | .localization, .selected => True
    | .control, .control => True
    | _, _ => False
  macroscopicRecord
    | .left => True
    | .right => True
    | .control => True
    | .unrecorded => False
  recordMadeDefiniteBy
    | .localization, .left, .selected => True
    | .localization, .right, .selected => True
    | .localization, .control, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False

/--
Uses the same dynamics token as `linearContext`, but gives the collapse
predicate a different interpretation.  This is the finite witness showing why
cross-context comparison needs `CollapseSemanticsAgreeAt`.
-/
def mismatchedLocalizationContext :
    ObjectiveLocalizationContext
      TestDescription TestState TestDynamics TestSystem TestRecord
        TestObservable TestValue TestRegime where
  completeness := testCompleteness
  predictions := testPredictions
  physicalSystem := isPhysicalSystem
  governs
    | .unitary, .target, .selected => True
    | .unitary, .observer, .selected => True
    | .unitary, .control, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  stochasticEvolution
    | .unitary, .selected => True
    | .control, .control => True
    | _, _ => False
  fundamentalCollapse
    | .unitary, .selected => True
    | .control, .control => True
    | _, _ => False
  spontaneouslyLocalizes
    | .unitary, .selected => True
    | .control, .control => True
    | _, _ => False
  macroscopicRecord
    | .left => True
    | .right => True
    | .control => True
    | .unrecorded => False
  recordMadeDefiniteBy
    | .unitary, .left, .selected => True
    | .unitary, .right, .selected => True
    | .unitary, .control, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False

def relationalContext :
    RelationalAssignmentContext
      TestDescription TestState TestDynamics TestSystem TestRegime where
  completeness := testCompleteness
  physicalSystem := isPhysicalSystem
  observerSystem
    | .observer => True
    | .control => True
    | _ => False
  consciousSystem
    | .control => True
    | _ => False
  governs
    | .unitary, .target, .selected => True
    | .unitary, .observer, .selected => True
    | .unitary, .control, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  stateAssignedRelativeTo
    | .relational, .low, .target, .observer, .selected => True
    | .relational, .high, .target, .observer, .selected => True
    | .relational, .low, .observer, .observer, .selected => True
    | .relational, .high, .observer, .observer, .selected => True
    | .relational, .low, .control, .observer, .selected => True
    | .relational, .high, .control, .observer, .selected => True
    | .control, .control, .control, .control, .control => True
    | _, _, _, _, _ => False
  stateAssignedAbsolutely
    | .baseline, .low, .target, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False

theorem supplemented_completion_commitment :
    supplementedContext.SupplementedDeterministicCompletionAt
      .baseline .completion .hiddenVariables .hidden .selected
        selectedObservable := by
  refine ⟨?_, ⟨.target, trivial⟩⟩
  exact
    ⟨baseline_is_incomplete, trivial,
      all_nonbaseline_descriptions_are_complete .completion (by decide),
      trivial, (by
        intro system physical
        cases system <;> simp_all [supplementedContext, isPhysicalSystem]),
      all_test_descriptions_are_empirically_equivalent _ _⟩

theorem universal_linear_commitment :
    linearContext.UniversalLinearRelativeStateAt
      .universal .unitary .selected := by
  refine ⟨?_, ⟨⟨.target, trivial⟩, ⟨.left, trivial⟩⟩⟩
  refine
    ⟨all_nonbaseline_descriptions_are_complete .universal (by decide),
      trivial, (by
        intro system physical
        cases system <;> simp_all [linearContext, isPhysicalSystem]),
      ?_, ?_, ?_⟩
  · intro collapse
    exact collapse
  · intro branch component
    cases branch <;> exact component
  · intro branch component
    cases branch
    · exact ⟨.observer, .left, trivial, trivial,
        trivial, trivial, trivial⟩
    · exact ⟨.observer, .right, trivial, trivial,
        trivial, trivial, trivial⟩
    · exact False.elim component

theorem objective_localization_commitment :
    localizationContext.ObjectiveStochasticLocalizationAt
      .collapse .universal .localization .selected
        selectedObservable := by
  refine ⟨?_, ⟨⟨.target, trivial⟩, ⟨.left, trivial⟩⟩⟩
  exact
    ⟨all_nonbaseline_descriptions_are_complete .collapse (by decide),
      trivial, trivial, trivial,
      (by
        intro system physical
        cases system <;> simp_all [localizationContext, isPhysicalSystem]),
      (by
        intro record macroscopic
        cases record <;> simp_all [localizationContext]),
      all_test_descriptions_are_empirically_equivalent _ _⟩

theorem mismatched_objective_localization_commitment :
    mismatchedLocalizationContext.ObjectiveStochasticLocalizationAt
      .collapse .universal .unitary .selected
        selectedObservable := by
  refine ⟨?_, ⟨⟨.target, trivial⟩, ⟨.left, trivial⟩⟩⟩
  exact
    ⟨all_nonbaseline_descriptions_are_complete .collapse (by decide),
      trivial, trivial, trivial,
      (by
        intro system physical
        cases system <;>
          simp_all [mismatchedLocalizationContext, isPhysicalSystem]),
      (by
        intro record macroscopic
        cases record <;> simp_all [mismatchedLocalizationContext]),
      all_test_descriptions_are_empirically_equivalent _ _⟩

theorem relational_state_commitment :
    relationalContext.RelationalStateAssignmentAt
      .relational .unitary .selected := by
  refine
    ⟨all_nonbaseline_descriptions_are_complete .relational (by decide),
      ⟨.observer, trivial, trivial, id⟩, ?_, ?_, ?_, ?_⟩
  · intro system physical
    cases system <;> simp_all [relationalContext, isPhysicalSystem]
  · intro candidate observerRole
    change relationalContext.observerSystem candidate at observerRole
    change relationalContext.physicalSystem candidate
    cases candidate <;> simp_all [relationalContext, isPhysicalSystem]
  · intro state subject represented physical
    refine ⟨.observer, trivial, trivial, ?_⟩
    cases state <;> cases subject <;>
      simp_all [relationalContext, isPhysicalSystem, testCompleteness]
  · intro state subject represented physical absolute
    cases state <;> cases subject <;>
      simp_all [relationalContext, isPhysicalSystem, testCompleteness]

theorem empirical_agreement_does_not_identify_dynamical_commitments :
    localizationContext.predictions.EmpiricallyEquivalent
        .universal .collapse .selected selectedObservable ∧
      linearContext.UniversalLinearRelativeStateAt
        .universal .unitary .selected ∧
      localizationContext.ObjectiveStochasticLocalizationAt
        .collapse .universal .localization .selected
          selectedObservable :=
  ⟨all_test_descriptions_are_empirically_equivalent _ _,
    universal_linear_commitment, objective_localization_commitment⟩

theorem definite_records_do_not_choose_between_branching_and_collapse :
    linearContext.BranchRelativeDefinitenessAt .universal .selected ∧
      localizationContext.MacroscopicDefinitenessAt
        .localization .selected :=
  ⟨universal_linear_commitment.1.2.2.2.2.2,
    objective_localization_commitment.1.2.2.2.2.2.1⟩

theorem shared_dynamics_token_without_collapse_semantic_agreement_is_consistent :
    linearContext.UniversalLinearRelativeStateAt
        .universal .unitary .selected ∧
      mismatchedLocalizationContext.ObjectiveStochasticLocalizationAt
        .collapse .universal .unitary .selected selectedObservable ∧
      ¬CollapseSemanticsAgreeAt
        linearContext mismatchedLocalizationContext
          .unitary .selected := by
  refine
    ⟨universal_linear_commitment,
      mismatched_objective_localization_commitment, ?_⟩
  intro agreement
  exact universal_linear_commitment.1.2.2.2.1
    (agreement.mpr
      mismatched_objective_localization_commitment.1.2.2.1)

theorem relational_observer_role_does_not_require_consciousness :
    ∃ candidate,
      relationalContext.observerSystem candidate ∧
        relationalContext.physicalSystem candidate ∧
        ¬relationalContext.consciousSystem candidate :=
  relational_assignment_uses_physical_not_necessarily_conscious_observers
    relationalContext .relational .unitary .selected
      relational_state_commitment

theorem relational_commitment_exhibits_physical_relative_assignment :
    ∃ state subject reference,
      relationalContext.completeness.physicallyAdmissible
          state .selected ∧
        relationalContext.completeness.representedBy
          .relational state .selected ∧
        relationalContext.observerSystem subject ∧
        relationalContext.physicalSystem subject ∧
        ¬relationalContext.consciousSystem subject ∧
        relationalContext.governs .unitary subject .selected ∧
        relationalContext.observerSystem reference ∧
        relationalContext.physicalSystem reference ∧
        relationalContext.stateAssignedRelativeTo
          .relational state subject reference .selected ∧
        ¬relationalContext.stateAssignedAbsolutely
          .relational state subject .selected :=
  relational_state_assignment_has_physical_relational_instance
    relationalContext .relational .unitary .selected
      relational_state_commitment

theorem quantum_interpretive_roles_distinguish_states_observables_records_and_control_regimes :
    testCompleteness.physicallyAdmissible .low .selected ∧
      testCompleteness.physicallyAdmissible .high .selected ∧
        ¬testCompleteness.physicallyAdmissible .control .selected ∧
          testCompleteness.physicallyAdmissible .control .control ∧
            testCompleteness.representedBy .baseline .low .selected ∧
              ¬testCompleteness.representedBy .baseline .high .selected ∧
                testPredictions.observableIn .spin .selected ∧
                  ¬testPredictions.observableIn .control .selected ∧
                    testPredictions.predicts .universal .spin .up ∧
                      ¬testPredictions.predicts .universal .spin .down ∧
                        testPredictions.predicts
                            .control .control .control ∧
                          ¬supplementedContext.physicalSystem .excluded ∧
                            supplementedContext.governs
                                .hidden .target .selected ∧
                              ¬supplementedContext.governs
                                  .hidden .target .control ∧
                                linearContext.branchComponent
                                    .left .universal .selected ∧
                                  linearContext.branchComponent
                                      .right .universal .selected ∧
                                    linearContext.recordInBranch
                                        .control .control .control .control ∧
                                      ¬localizationContext.macroscopicRecord
                                          .unrecorded ∧
                                        localizationContext.recordMadeDefiniteBy
                                            .control .control .control ∧
                                          relationalContext.observerSystem
                                              .observer ∧
                                            ¬relationalContext.consciousSystem
                                                .observer ∧
                                              relationalContext.consciousSystem
                                                .control := by
  simp [testCompleteness, testPredictions, supplementedContext,
    linearContext, localizationContext, relationalContext, isPhysicalSystem]

def emptySupplementedScope :
    SupplementedCompletionContext
      TestDescription TestState TestSupplement TestDynamics TestSystem
        TestObservable TestValue TestRegime where
  completeness := testCompleteness
  predictions := testPredictions
  extendsWith
    | .baseline, .hiddenVariables, .completion => True
    | .control, .control, .control => True
    | _, _, _ => False
  physicalSystem := fun _ => False
  governs
    | .hidden, .target, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  deterministicEvolution
    | .hidden, .selected => True
    | .control, .control => True
    | _, _ => False

theorem supplemented_completion_law_is_vacuous_without_physical_system :
    emptySupplementedScope.SupplementedDeterministicCompletionLawAt
        .baseline .completion .hiddenVariables .hidden .selected
          selectedObservable ∧
      ¬emptySupplementedScope.PhysicalSystemScopeInhabited ∧
      ¬emptySupplementedScope.SupplementedDeterministicCompletionAt
        .baseline .completion .hiddenVariables .hidden .selected
          selectedObservable := by
  refine ⟨?_, ?_, ?_⟩
  · exact
      ⟨baseline_is_incomplete, trivial,
        all_nonbaseline_descriptions_are_complete .completion (by decide),
        trivial, (fun _ physical => False.elim physical),
        all_test_descriptions_are_empirically_equivalent _ _⟩
  · intro inhabited
    rcases inhabited with ⟨_, physical⟩
    exact physical
  · intro commitment
    rcases commitment.2 with ⟨_, physical⟩
    exact physical

def emptyRelativeStateScope :
    LinearRelativeStateContext
      TestDescription TestState TestDynamics TestSystem TestBranch TestRecord
        TestRegime where
  completeness := testCompleteness
  physicalSystem := fun _ => False
  observerSystem
    | .observer => True
    | .control => True
    | _ => False
  governs
    | .unitary, .target, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  linearEvolution
    | .unitary, .selected => True
    | .control, .control => True
    | _, _ => False
  fundamentalCollapse
    | .localization, .selected => True
    | _, _ => False
  branchComponent := fun _ _ _ => False
  branchRetained
    | .left, .universal, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  systemInBranch
    | .target, .left, .universal, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  recordInBranch
    | .left, .left, .universal, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  recordDefiniteFor
    | .left, .observer, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False

theorem universal_relative_state_law_is_vacuous_without_systems_or_branches :
    emptyRelativeStateScope.UniversalLinearRelativeStateLawAt
        .universal .unitary .selected ∧
      ¬emptyRelativeStateScope.PhysicalSystemScopeInhabited ∧
      ¬emptyRelativeStateScope.BranchComponentScopeInhabitedAt
        .universal .selected ∧
      ¬emptyRelativeStateScope.UniversalLinearRelativeStateAt
        .universal .unitary .selected := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine
      ⟨all_nonbaseline_descriptions_are_complete .universal (by decide),
        trivial, (fun _ physical => False.elim physical),
        id,
        (fun _ component => False.elim component),
        (fun _ component => False.elim component)⟩
  · intro inhabited
    rcases inhabited with ⟨_, physical⟩
    exact physical
  · intro inhabited
    rcases inhabited with ⟨_, component⟩
    exact component
  · intro commitment
    rcases commitment.2.1 with ⟨_, physical⟩
    exact physical

def emptyObjectiveScope :
    ObjectiveLocalizationContext
      TestDescription TestState TestDynamics TestSystem TestRecord
        TestObservable TestValue TestRegime where
  completeness := testCompleteness
  predictions := testPredictions
  physicalSystem := fun _ => False
  governs
    | .localization, .target, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  stochasticEvolution
    | .localization, .selected => True
    | .control, .control => True
    | _, _ => False
  fundamentalCollapse
    | .localization, .selected => True
    | .control, .control => True
    | _, _ => False
  spontaneouslyLocalizes
    | .localization, .selected => True
    | .control, .control => True
    | _, _ => False
  macroscopicRecord := fun _ => False
  recordMadeDefiniteBy
    | .localization, .right, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False

theorem objective_localization_law_is_vacuous_without_physical_system_or_record :
    emptyObjectiveScope.ObjectiveStochasticLocalizationLawAt
        .collapse .universal .localization .selected
          selectedObservable ∧
      ¬emptyObjectiveScope.PhysicalSystemScopeInhabited ∧
      ¬emptyObjectiveScope.MacroscopicRecordScopeInhabited ∧
      ¬emptyObjectiveScope.ObjectiveStochasticLocalizationAt
        .collapse .universal .localization .selected
          selectedObservable := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact
      ⟨all_nonbaseline_descriptions_are_complete .collapse (by decide),
        trivial, trivial, trivial, (fun _ physical => False.elim physical),
        (fun _ macroscopic => False.elim macroscopic),
        all_test_descriptions_are_empirically_equivalent _ _⟩
  · intro inhabited
    rcases inhabited with ⟨_, physical⟩
    exact physical
  · intro inhabited
    rcases inhabited with ⟨_, macroscopic⟩
    exact macroscopic
  · intro commitment
    rcases commitment.2.1 with ⟨_, physical⟩
    exact physical

def emptyRelationalAssignmentScope :
    RelationalAssignmentContext
      TestDescription TestState TestDynamics TestSystem TestRegime where
  completeness :=
    { physicallyAdmissible := fun _ _ => False
      representedBy := fun _ _ _ => False }
  physicalSystem
    | .target => True
    | .control => True
    | .observer => False
    | .excluded => False
  observerSystem := fun _ => False
  consciousSystem
    | .target => True
    | .control => True
    | .observer => False
    | .excluded => False
  governs
    | .unitary, .target, .selected => True
    | .unitary, .control, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  stateAssignedRelativeTo
    | .relational, .low, .target, .observer, .selected => True
    | .control, .control, .control, .control, .control => True
    | _, _, _, _, _ => False
  stateAssignedAbsolutely
    | .baseline, .low, .target, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False

theorem relational_state_assignment_law_is_vacuous_without_state_or_observer :
    emptyRelationalAssignmentScope.RelationalStateAssignmentLawAt
        .relational .unitary .selected ∧
      ¬emptyRelationalAssignmentScope.completeness.CompleteAt
        .relational .selected ∧
      ¬emptyRelationalAssignmentScope.HasNonconsciousObserver ∧
      ¬emptyRelationalAssignmentScope.RelationalStateAssignmentAt
        .relational .unitary .selected := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact
      ⟨(fun system physical => by
          cases system
          · exact trivial
          · exact False.elim physical
          · exact trivial
          · exact False.elim physical),
        (fun _ observer => False.elim observer),
        (fun _ _ represented _ => False.elim represented),
        (fun _ _ represented _ => False.elim represented)⟩
  · intro complete
    rcases complete.1 with ⟨_, admissible⟩
    exact admissible
  · intro inhabited
    rcases inhabited with ⟨_, role, _physical, _notConscious⟩
    exact role
  · intro commitment
    rcases commitment.1.1 with ⟨_, admissible⟩
    exact admissible

theorem empty_interpretive_scopes_retain_inhabited_carriers_and_control_commitments :
    ¬emptySupplementedScope.physicalSystem .target ∧
      supplementedContext.physicalSystem .target ∧
      ¬emptyRelativeStateScope.branchComponent
          .left .universal .selected ∧
      linearContext.branchComponent .left .universal .selected ∧
      emptyRelativeStateScope.branchRetained .left .universal .selected ∧
      ¬emptyObjectiveScope.macroscopicRecord .right ∧
      localizationContext.macroscopicRecord .right ∧
      emptyObjectiveScope.recordMadeDefiniteBy
          .localization .right .selected ∧
      emptyRelationalAssignmentScope.physicalSystem .target ∧
      ¬emptyRelationalAssignmentScope.observerSystem .observer ∧
      relationalContext.observerSystem .observer ∧
      supplementedContext.SupplementedDeterministicCompletionAt
        .baseline .completion .hiddenVariables .hidden .selected
          selectedObservable ∧
      linearContext.UniversalLinearRelativeStateAt
        .universal .unitary .selected ∧
      localizationContext.ObjectiveStochasticLocalizationAt
        .collapse .universal .localization .selected
          selectedObservable ∧
      relationalContext.RelationalStateAssignmentAt
        .relational .unitary .selected :=
  ⟨id, trivial, id, trivial, trivial, id, trivial, trivial,
    trivial, id, trivial,
    supplemented_completion_commitment, universal_linear_commitment,
    objective_localization_commitment, relational_state_commitment⟩

end Countermodels

end PhysicsLogic.Paradigm.QuantumInterpretiveCommitments
