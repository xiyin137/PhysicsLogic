/-!
# Mathematical Quantities and Physical Values

A mathematical state, mathematical quantity, and assigned mathematical value
do not become a physical state, physical quantity, and physical value merely
because relations have been named as representations. A separate
proposition-valued faithfulness bridge is required.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.MathematicsAndNature

universe uSystem uPhysicalState uMathematicalState uPhysicalQuantity
  uMathematicalQuantity uPhysicalValue uMathematicalValue uRegime

structure QuantityRepresentationContext
    (System : Type uSystem)
    (PhysicalState : Type uPhysicalState)
    (MathematicalState : Type uMathematicalState)
    (PhysicalQuantity : Type uPhysicalQuantity)
    (MathematicalQuantity : Type uMathematicalQuantity)
    (PhysicalValue : Type uPhysicalValue)
    (MathematicalValue : Type uMathematicalValue)
    (Regime : Type uRegime) where
  physicallyHasValueAt :
    PhysicalQuantity → PhysicalState → System → PhysicalValue → Regime → Prop
  mathematicalStateAdmissibleAt : MathematicalState → Regime → Prop
  mathematicalQuantityAdmissibleAt : MathematicalQuantity → Regime → Prop
  representsStateAt :
    MathematicalState → PhysicalState → System → Regime → Prop
  representsQuantityAt :
    MathematicalQuantity → PhysicalQuantity → System → Regime → Prop
  assignsValueAt :
    MathematicalQuantity → MathematicalState → MathematicalValue →
      Regime → Prop
  representsValueAt :
    MathematicalValue → PhysicalValue → MathematicalQuantity →
      PhysicalQuantity → Regime → Prop

variable
  {System : Type uSystem}
  {PhysicalState : Type uPhysicalState}
  {MathematicalState : Type uMathematicalState}
  {PhysicalQuantity : Type uPhysicalQuantity}
  {MathematicalQuantity : Type uMathematicalQuantity}
  {PhysicalValue : Type uPhysicalValue}
  {MathematicalValue : Type uMathematicalValue}
  {Regime : Type uRegime}

def QuantityRepresentationContext.RepresentationalSetupAt
    (context :
      QuantityRepresentationContext
        System PhysicalState MathematicalState PhysicalQuantity
          MathematicalQuantity PhysicalValue MathematicalValue Regime)
    (mathematicalState : MathematicalState)
    (physicalState : PhysicalState)
    (mathematicalQuantity : MathematicalQuantity)
    (physicalQuantity : PhysicalQuantity)
    (system : System) (regime : Regime) : Prop :=
  context.mathematicalStateAdmissibleAt mathematicalState regime ∧
    context.mathematicalQuantityAdmissibleAt mathematicalQuantity regime ∧
      context.representsStateAt
          mathematicalState physicalState system regime ∧
        context.representsQuantityAt
          mathematicalQuantity physicalQuantity system regime

/--
A concrete mathematical assignment whose state, quantity, and value all have
the selected representation relations.  This proposition deliberately stops
before asserting that the physical quantity possesses the represented value.
-/
def QuantityRepresentationContext.AssignedRepresentedValueAt
    (context :
      QuantityRepresentationContext
        System PhysicalState MathematicalState PhysicalQuantity
          MathematicalQuantity PhysicalValue MathematicalValue Regime)
    (mathematicalState : MathematicalState)
    (physicalState : PhysicalState)
    (mathematicalQuantity : MathematicalQuantity)
    (physicalQuantity : PhysicalQuantity)
    (mathematicalValue : MathematicalValue)
    (physicalValue : PhysicalValue)
    (system : System) (regime : Regime) : Prop :=
  context.RepresentationalSetupAt
      mathematicalState physicalState mathematicalQuantity physicalQuantity
        system regime ∧
    context.assignsValueAt
        mathematicalQuantity mathematicalState mathematicalValue regime ∧
      context.representsValueAt
        mathematicalValue physicalValue mathematicalQuantity physicalQuantity
          regime

/--
The selected mathematical and physical quantities have at least one complete
state-and-value representation instance.  Unlike an established represented
value, this witness contains no physical-value conclusion.
-/
def QuantityRepresentationContext.ValueBearingRepresentationAt
    (context :
      QuantityRepresentationContext
        System PhysicalState MathematicalState PhysicalQuantity
          MathematicalQuantity PhysicalValue MathematicalValue Regime)
    (mathematicalQuantity : MathematicalQuantity)
    (physicalQuantity : PhysicalQuantity)
    (system : System) (regime : Regime) : Prop :=
  ∃ mathematicalState physicalState mathematicalValue physicalValue,
    context.AssignedRepresentedValueAt
      mathematicalState physicalState mathematicalQuantity physicalQuantity
        mathematicalValue physicalValue system regime

/--
The universal soundness law for assignments made through the selected
quantity representation. Every application consumes the complete state and
quantity representation setup. The law may still hold vacuously when no
complete represented assignment exists; `FaithfullyRepresentsAt` separately
requires a concrete witness.
-/
def QuantityRepresentationContext.AssignmentSoundAt
    (context :
      QuantityRepresentationContext
        System PhysicalState MathematicalState PhysicalQuantity
          MathematicalQuantity PhysicalValue MathematicalValue Regime)
    (mathematicalQuantity : MathematicalQuantity)
    (physicalQuantity : PhysicalQuantity)
    (system : System) (regime : Regime) : Prop :=
  ∀ mathematicalState physicalState mathematicalValue physicalValue,
    context.AssignedRepresentedValueAt
        mathematicalState physicalState mathematicalQuantity physicalQuantity
          mathematicalValue physicalValue system regime →
      context.physicallyHasValueAt
        physicalQuantity physicalState system physicalValue regime

/--
A selected mathematical quantity faithfully represents a physical quantity
when it has a concrete value-bearing representation instance and every such
assignment is physically sound in the stated system and regime.
-/
def QuantityRepresentationContext.FaithfullyRepresentsAt
    (context :
      QuantityRepresentationContext
        System PhysicalState MathematicalState PhysicalQuantity
          MathematicalQuantity PhysicalValue MathematicalValue Regime)
    (mathematicalQuantity : MathematicalQuantity)
    (physicalQuantity : PhysicalQuantity)
    (system : System) (regime : Regime) : Prop :=
  context.ValueBearingRepresentationAt
      mathematicalQuantity physicalQuantity system regime ∧
    context.AssignmentSoundAt
      mathematicalQuantity physicalQuantity system regime

/--
Active unfaithfulness is a complete represented assignment whose represented
physical value is absent from the physical state.  It is stronger than merely
negating `FaithfullyRepresentsAt`, which can also fail for lack of any value-
bearing representation instance.
-/
def QuantityRepresentationContext.UnfaithfullyRepresentsAt
    (context :
      QuantityRepresentationContext
        System PhysicalState MathematicalState PhysicalQuantity
          MathematicalQuantity PhysicalValue MathematicalValue Regime)
    (mathematicalQuantity : MathematicalQuantity)
    (physicalQuantity : PhysicalQuantity)
    (system : System) (regime : Regime) : Prop :=
  ∃ mathematicalState physicalState mathematicalValue physicalValue,
    context.AssignedRepresentedValueAt
        mathematicalState physicalState mathematicalQuantity physicalQuantity
          mathematicalValue physicalValue system regime ∧
      ¬context.physicallyHasValueAt
        physicalQuantity physicalState system physicalValue regime

def QuantityRepresentationContext.EstablishedRepresentedValueAt
    (context :
      QuantityRepresentationContext
        System PhysicalState MathematicalState PhysicalQuantity
          MathematicalQuantity PhysicalValue MathematicalValue Regime)
    (mathematicalState : MathematicalState)
    (physicalState : PhysicalState)
    (mathematicalQuantity : MathematicalQuantity)
    (physicalQuantity : PhysicalQuantity)
    (mathematicalValue : MathematicalValue)
    (physicalValue : PhysicalValue)
    (system : System) (regime : Regime) : Prop :=
  context.AssignedRepresentedValueAt
      mathematicalState physicalState mathematicalQuantity physicalQuantity
        mathematicalValue physicalValue system regime ∧
    context.physicallyHasValueAt
      physicalQuantity physicalState system physicalValue regime

/-- Literal readback of nonempty, sound representation. The seven relation
families remain explicit: their physical interpretation is not proved here.
This is soundness of admitted assignments, not coverage of all physical
states, empirical confirmation, or an error-tolerant notion of accuracy. -/
theorem faithful_representation_iff_nonempty_sound_assignments
    (context :
      QuantityRepresentationContext
        System PhysicalState MathematicalState PhysicalQuantity
          MathematicalQuantity PhysicalValue MathematicalValue Regime)
    (mathematicalQuantity : MathematicalQuantity)
    (physicalQuantity : PhysicalQuantity)
    (system : System) (regime : Regime) :
    context.FaithfullyRepresentsAt
        mathematicalQuantity physicalQuantity system regime ↔
      (∃ mathematicalState physicalState mathematicalValue physicalValue,
        context.mathematicalStateAdmissibleAt mathematicalState regime ∧
        context.mathematicalQuantityAdmissibleAt mathematicalQuantity regime ∧
        context.representsStateAt mathematicalState physicalState system regime ∧
        context.representsQuantityAt mathematicalQuantity physicalQuantity system regime ∧
        context.assignsValueAt mathematicalQuantity mathematicalState mathematicalValue regime ∧
        context.representsValueAt mathematicalValue physicalValue mathematicalQuantity
          physicalQuantity regime) ∧
      (∀ mathematicalState physicalState mathematicalValue physicalValue,
        context.mathematicalStateAdmissibleAt mathematicalState regime →
        context.mathematicalQuantityAdmissibleAt mathematicalQuantity regime →
        context.representsStateAt mathematicalState physicalState system regime →
        context.representsQuantityAt mathematicalQuantity physicalQuantity system regime →
        context.assignsValueAt mathematicalQuantity mathematicalState mathematicalValue regime →
        context.representsValueAt mathematicalValue physicalValue mathematicalQuantity
          physicalQuantity regime →
        context.physicallyHasValueAt physicalQuantity physicalState system physicalValue regime) := by
  constructor
  · rintro ⟨⟨ms, ps, mv, pv, setup, assignment, value⟩, sound⟩
    refine ⟨⟨ms, ps, mv, pv, setup.1, setup.2.1, setup.2.2.1, setup.2.2.2,
      assignment, value⟩, ?_⟩
    intro ms ps mv pv state quantity stateRep quantityRep assignment value
    exact sound ms ps mv pv ⟨⟨state, quantity, stateRep, quantityRep⟩, assignment, value⟩
  · rintro ⟨⟨ms, ps, mv, pv, state, quantity, stateRep, quantityRep,
      assignment, value⟩, sound⟩
    refine ⟨⟨ms, ps, mv, pv, ⟨state, quantity, stateRep, quantityRep⟩,
      assignment, value⟩, ?_⟩
    rintro ms ps mv pv ⟨setup, assignment, value⟩
    exact sound ms ps mv pv setup.1 setup.2.1 setup.2.2.1 setup.2.2.2 assignment value

/-- The shared assignment packages the same six premises as the former
curried soundness law. It adds neither physical truth nor state coverage. -/
theorem assignment_soundness_iff_explicit_assignments
    (context : QuantityRepresentationContext
      System PhysicalState MathematicalState PhysicalQuantity
        MathematicalQuantity PhysicalValue MathematicalValue Regime)
    (mathematicalQuantity : MathematicalQuantity) (physicalQuantity : PhysicalQuantity)
    (system : System) (regime : Regime) :
    context.AssignmentSoundAt mathematicalQuantity physicalQuantity system regime ↔
      ∀ mathematicalState physicalState mathematicalValue physicalValue,
        context.mathematicalStateAdmissibleAt mathematicalState regime →
        context.mathematicalQuantityAdmissibleAt mathematicalQuantity regime →
        context.representsStateAt mathematicalState physicalState system regime →
        context.representsQuantityAt mathematicalQuantity physicalQuantity system regime →
        context.assignsValueAt mathematicalQuantity mathematicalState mathematicalValue regime →
        context.representsValueAt mathematicalValue physicalValue mathematicalQuantity
          physicalQuantity regime →
        context.physicallyHasValueAt physicalQuantity physicalState system physicalValue regime := by
  constructor
  · intro sound ms ps mv pv state quantity stateRep quantityRep assignment value
    exact sound ms ps mv pv ⟨⟨state, quantity, stateRep, quantityRep⟩, assignment, value⟩
  · intro sound ms ps mv pv assigned
    exact sound ms ps mv pv assigned.1.1 assigned.1.2.1 assigned.1.2.2.1
      assigned.1.2.2.2 assigned.2.1 assigned.2.2

/-- Physical value remains an additional conjunct. A complete mathematical
assignment alone cannot supply it. This expands the entire former definition. -/
theorem established_value_iff_explicit_assignment_and_physical_value
    (context : QuantityRepresentationContext
      System PhysicalState MathematicalState PhysicalQuantity
        MathematicalQuantity PhysicalValue MathematicalValue Regime)
    (mathematicalState : MathematicalState) (physicalState : PhysicalState)
    (mathematicalQuantity : MathematicalQuantity) (physicalQuantity : PhysicalQuantity)
    (mathematicalValue : MathematicalValue) (physicalValue : PhysicalValue)
    (system : System) (regime : Regime) :
    context.EstablishedRepresentedValueAt mathematicalState physicalState mathematicalQuantity
        physicalQuantity mathematicalValue physicalValue system regime ↔
      context.mathematicalStateAdmissibleAt mathematicalState regime ∧
      context.mathematicalQuantityAdmissibleAt mathematicalQuantity regime ∧
      context.representsStateAt mathematicalState physicalState system regime ∧
      context.representsQuantityAt mathematicalQuantity physicalQuantity system regime ∧
      context.assignsValueAt mathematicalQuantity mathematicalState mathematicalValue regime ∧
      context.representsValueAt mathematicalValue physicalValue mathematicalQuantity physicalQuantity regime ∧
      context.physicallyHasValueAt physicalQuantity physicalState system physicalValue regime := by
  constructor
  · rintro ⟨⟨setup, assignment, value⟩, physical⟩
    exact ⟨setup.1, setup.2.1, setup.2.2.1, setup.2.2.2, assignment, value, physical⟩
  · rintro ⟨state, quantity, stateRep, quantityRep, assignment, value, physical⟩
    exact ⟨⟨⟨state, quantity, stateRep, quantityRep⟩, assignment, value⟩, physical⟩

theorem faithful_assignment_establishes_physical_quantity_value
    (context :
      QuantityRepresentationContext
        System PhysicalState MathematicalState PhysicalQuantity
          MathematicalQuantity PhysicalValue MathematicalValue Regime)
    (mathematicalState : MathematicalState)
    (physicalState : PhysicalState)
    (mathematicalQuantity : MathematicalQuantity)
    (physicalQuantity : PhysicalQuantity)
    (mathematicalValue : MathematicalValue)
    (physicalValue : PhysicalValue)
    (system : System) (regime : Regime)
    (setup :
      context.RepresentationalSetupAt
        mathematicalState physicalState mathematicalQuantity physicalQuantity
          system regime)
    (assignment :
      context.assignsValueAt
        mathematicalQuantity mathematicalState mathematicalValue regime)
    (valueRepresentation :
      context.representsValueAt
        mathematicalValue physicalValue mathematicalQuantity physicalQuantity
          regime)
    (faithful :
      context.FaithfullyRepresentsAt
        mathematicalQuantity physicalQuantity system regime) :
    context.EstablishedRepresentedValueAt
      mathematicalState physicalState mathematicalQuantity physicalQuantity
        mathematicalValue physicalValue system regime := by
  have physical :=
    faithful.2 mathematicalState physicalState mathematicalValue
      physicalValue ⟨setup, assignment, valueRepresentation⟩
  exact ⟨⟨setup, assignment, valueRepresentation⟩, physical⟩

theorem faithful_representation_establishes_some_physical_value
    (context :
      QuantityRepresentationContext
        System PhysicalState MathematicalState PhysicalQuantity
          MathematicalQuantity PhysicalValue MathematicalValue Regime)
    (mathematicalQuantity : MathematicalQuantity)
    (physicalQuantity : PhysicalQuantity)
    (system : System) (regime : Regime)
    (faithful :
      context.FaithfullyRepresentsAt
        mathematicalQuantity physicalQuantity system regime) :
    ∃ mathematicalState physicalState mathematicalValue physicalValue,
      context.EstablishedRepresentedValueAt
        mathematicalState physicalState mathematicalQuantity physicalQuantity
          mathematicalValue physicalValue system regime := by
  rcases faithful.1 with
    ⟨mathematicalState, physicalState, mathematicalValue, physicalValue,
      representedAssignment⟩
  exact
    ⟨mathematicalState, physicalState, mathematicalValue, physicalValue,
      faithful_assignment_establishes_physical_quantity_value
        context mathematicalState physicalState mathematicalQuantity
          physicalQuantity mathematicalValue physicalValue system regime
            representedAssignment.1 representedAssignment.2.1
              representedAssignment.2.2 faithful⟩

theorem faithful_representation_contains_value_bearing_assignment
    (context :
      QuantityRepresentationContext
        System PhysicalState MathematicalState PhysicalQuantity
          MathematicalQuantity PhysicalValue MathematicalValue Regime)
    (mathematicalQuantity : MathematicalQuantity)
    (physicalQuantity : PhysicalQuantity)
    (system : System) (regime : Regime)
    (faithful :
      context.FaithfullyRepresentsAt
        mathematicalQuantity physicalQuantity system regime) :
    context.ValueBearingRepresentationAt
      mathematicalQuantity physicalQuantity system regime :=
  faithful.1

theorem unfaithful_representation_refutes_faithfulness
    (context :
      QuantityRepresentationContext
        System PhysicalState MathematicalState PhysicalQuantity
          MathematicalQuantity PhysicalValue MathematicalValue Regime)
    (mathematicalQuantity : MathematicalQuantity)
    (physicalQuantity : PhysicalQuantity)
    (system : System) (regime : Regime)
    (unfaithful :
      context.UnfaithfullyRepresentsAt
        mathematicalQuantity physicalQuantity system regime) :
    ¬context.FaithfullyRepresentsAt
      mathematicalQuantity physicalQuantity system regime := by
  intro faithful
  rcases unfaithful with
    ⟨mathematicalState, physicalState, mathematicalValue, physicalValue,
      representedAssignment, absent⟩
  exact absent
    (faithful.2 mathematicalState physicalState mathematicalValue physicalValue
      representedAssignment)

namespace Countermodels

inductive TestPhysicalState where
  | preparedSample
  | controlSample
deriving DecidableEq

inductive TestMathematicalState where
  | selectedModel
  | controlModel
deriving DecidableEq

inductive TestPhysicalQuantity where
  | electricCharge
  | backgroundTemperature
deriving DecidableEq

inductive TestMathematicalQuantity where
  | chargeCoordinate
  | temperatureCoordinate
deriving DecidableEq

inductive TestPhysicalValue where
  | actual
  | spurious
deriving DecidableEq

inductive TestMathematicalValue where
  | selectedValue
  | alternateValue
deriving DecidableEq

def modelRepresentsPhysicalState
    (mathematicalState : TestMathematicalState)
    (physicalState : TestPhysicalState) : Prop :=
  (mathematicalState = .selectedModel /\
    physicalState = .preparedSample) \/
    (mathematicalState = .controlModel /\
      physicalState = .controlSample)

def coordinateRepresentsPhysicalQuantity
    (mathematicalQuantity : TestMathematicalQuantity)
    (physicalQuantity : TestPhysicalQuantity) : Prop :=
  (mathematicalQuantity = .chargeCoordinate /\
    physicalQuantity = .electricCharge) \/
    (mathematicalQuantity = .temperatureCoordinate /\
      physicalQuantity = .backgroundTemperature)

def physicalChargeValuePresent
    (physicalQuantity : TestPhysicalQuantity)
    (physicalState : TestPhysicalState)
    (physicalValue : TestPhysicalValue) : Prop :=
  physicalQuantity = .electricCharge /\
    physicalState = .preparedSample /\
      physicalValue = .actual

theorem model_state_and_quantity_representation_distinguish_physical_roles :
    modelRepresentsPhysicalState .selectedModel .preparedSample /\
      modelRepresentsPhysicalState .controlModel .controlSample /\
        Not (modelRepresentsPhysicalState
          .selectedModel .controlSample) /\
          coordinateRepresentsPhysicalQuantity
              .chargeCoordinate .electricCharge /\
            coordinateRepresentsPhysicalQuantity
                .temperatureCoordinate .backgroundTemperature /\
              Not (coordinateRepresentsPhysicalQuantity
                .chargeCoordinate .backgroundTemperature) := by
  simp [modelRepresentsPhysicalState, coordinateRepresentsPhysicalQuantity]

def namedRelationsWithoutAssignment :
    QuantityRepresentationContext
      Unit TestPhysicalState TestMathematicalState
        TestPhysicalQuantity TestMathematicalQuantity
        TestPhysicalValue TestMathematicalValue Unit where
  physicallyHasValueAt := fun quantity state _ value _ =>
    physicalChargeValuePresent quantity state value
  mathematicalStateAdmissibleAt := fun state _ =>
    state = .selectedModel
  mathematicalQuantityAdmissibleAt := fun quantity _ =>
    quantity = .chargeCoordinate
  representsStateAt := fun mathematical physical _ _ =>
    modelRepresentsPhysicalState mathematical physical
  representsQuantityAt := fun mathematical physical _ _ =>
    coordinateRepresentsPhysicalQuantity mathematical physical
  assignsValueAt := fun quantity state value _ =>
    quantity = .temperatureCoordinate /\
      state = .controlModel /\
        value = .alternateValue
  representsValueAt := fun mathematical physical quantity target _ =>
    mathematical = .selectedValue /\
      physical = .actual /\
        quantity = .chargeCoordinate /\
          target = .electricCharge

theorem assignment_soundness_without_a_value_assignment_is_vacuous :
    namedRelationsWithoutAssignment.AssignmentSoundAt
        .chargeCoordinate .electricCharge () () ∧
      ¬namedRelationsWithoutAssignment.FaithfullyRepresentsAt
          .chargeCoordinate .electricCharge () () ∧
        ¬namedRelationsWithoutAssignment.UnfaithfullyRepresentsAt
          .chargeCoordinate .electricCharge () () := by
  constructor
  · intro mathematicalState physicalState mathematicalValue physicalValue
      assigned
    exact TestMathematicalQuantity.noConfusion assigned.2.1.1
  · constructor
    · intro faithful
      rcases faithful.1 with
        ⟨mathematicalState, physicalState, mathematicalValue, physicalValue,
          representedAssignment⟩
      exact TestMathematicalQuantity.noConfusion
        representedAssignment.2.1.1
    · intro unfaithful
      rcases unfaithful with
        ⟨mathematicalState, physicalState, mathematicalValue, physicalValue,
          representedAssignment, absent⟩
      exact TestMathematicalQuantity.noConfusion
        representedAssignment.2.1.1

def assignedWithoutQuantityRepresentation :
    QuantityRepresentationContext
      Unit TestPhysicalState TestMathematicalState
        TestPhysicalQuantity TestMathematicalQuantity
        TestPhysicalValue TestMathematicalValue Unit where
  physicallyHasValueAt := fun quantity state _ value _ =>
    physicalChargeValuePresent quantity state value
  mathematicalStateAdmissibleAt := fun state _ =>
    state = .selectedModel
  mathematicalQuantityAdmissibleAt := fun quantity _ =>
    quantity = .chargeCoordinate
  representsStateAt := fun mathematical physical _ _ =>
    modelRepresentsPhysicalState mathematical physical
  representsQuantityAt := fun mathematical physical _ _ =>
    mathematical = .temperatureCoordinate /\
      physical = .backgroundTemperature
  assignsValueAt := fun quantity state value _ =>
    quantity = .chargeCoordinate /\
      state = .selectedModel /\
        value = .selectedValue
  representsValueAt := fun mathematical physical quantity target _ =>
    mathematical = .selectedValue /\
      physical = .actual /\
        quantity = .chargeCoordinate /\
          target = .electricCharge

theorem assignment_without_quantity_representation_is_not_faithful :
    assignedWithoutQuantityRepresentation.AssignmentSoundAt
        .chargeCoordinate .electricCharge () () ∧
      assignedWithoutQuantityRepresentation.assignsValueAt
          .chargeCoordinate .selectedModel .selectedValue () ∧
        ¬assignedWithoutQuantityRepresentation.FaithfullyRepresentsAt
          .chargeCoordinate .electricCharge () () := by
  constructor
  · intro mathematicalState physicalState mathematicalValue physicalValue
      assigned
    exact TestMathematicalQuantity.noConfusion assigned.1.2.2.2.1
  · constructor
    · exact ⟨rfl, rfl, rfl⟩
    · intro faithful
      rcases faithful.1 with
        ⟨mathematicalState, physicalState, mathematicalValue, physicalValue,
          representedAssignment⟩
      exact TestMathematicalQuantity.noConfusion
        representedAssignment.1.2.2.2.1

def assignedButPhysicallyWrong :
    QuantityRepresentationContext
      Unit TestPhysicalState TestMathematicalState
        TestPhysicalQuantity TestMathematicalQuantity
        TestPhysicalValue TestMathematicalValue Unit where
  physicallyHasValueAt := fun quantity state _ value _ =>
    physicalChargeValuePresent quantity state value
  mathematicalStateAdmissibleAt := fun state _ =>
    state = .selectedModel
  mathematicalQuantityAdmissibleAt := fun quantity _ =>
    quantity = .chargeCoordinate
  representsStateAt := fun mathematical physical _ _ =>
    modelRepresentsPhysicalState mathematical physical
  representsQuantityAt := fun mathematical physical _ _ =>
    coordinateRepresentsPhysicalQuantity mathematical physical
  assignsValueAt := fun quantity state value _ =>
    quantity = .chargeCoordinate /\
      state = .selectedModel /\
        value = .selectedValue
  representsValueAt := fun mathematical physical quantity target _ =>
    mathematical = .selectedValue /\
      physical = .spurious /\
        quantity = .chargeCoordinate /\
          target = .electricCharge

theorem selected_physical_charge_distinguishes_actual_and_spurious_values :
    assignedButPhysicallyWrong.physicallyHasValueAt
        .electricCharge .preparedSample () .actual () /\
      Not (assignedButPhysicallyWrong.physicallyHasValueAt
        .electricCharge .preparedSample () .spurious ()) := by
  simp [assignedButPhysicallyWrong, physicalChargeValuePresent]

theorem assignment_and_named_representation_do_not_establish_physical_value :
    assignedButPhysicallyWrong.RepresentationalSetupAt
        .selectedModel .preparedSample
          .chargeCoordinate .electricCharge () () ∧
      assignedButPhysicallyWrong.assignsValueAt
          .chargeCoordinate .selectedModel .selectedValue () ∧
      assignedButPhysicallyWrong.representsValueAt
          .selectedValue .spurious
            .chargeCoordinate .electricCharge () ∧
      ¬assignedButPhysicallyWrong.physicallyHasValueAt
          .electricCharge .preparedSample () .spurious () ∧
      assignedButPhysicallyWrong.UnfaithfullyRepresentsAt
          .chargeCoordinate .electricCharge () () ∧
      ¬assignedButPhysicallyWrong.FaithfullyRepresentsAt
          .chargeCoordinate .electricCharge () () := by
  have setup :
      assignedButPhysicallyWrong.RepresentationalSetupAt
        .selectedModel .preparedSample
          .chargeCoordinate .electricCharge () () :=
    ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩⟩
  have assignment :
      assignedButPhysicallyWrong.assignsValueAt
        .chargeCoordinate .selectedModel .selectedValue () :=
    ⟨rfl, rfl, rfl⟩
  have representation :
      assignedButPhysicallyWrong.representsValueAt
        .selectedValue .spurious
          .chargeCoordinate .electricCharge () :=
    ⟨rfl, rfl, rfl, rfl⟩
  have absent :
      ¬assignedButPhysicallyWrong.physicallyHasValueAt
        .electricCharge .preparedSample () .spurious () := by
    intro present
    exact TestPhysicalValue.noConfusion present.2.2
  have unfaithful :
      assignedButPhysicallyWrong.UnfaithfullyRepresentsAt
        .chargeCoordinate .electricCharge () () :=
    ⟨.selectedModel, .preparedSample, .selectedValue, .spurious,
      ⟨setup, assignment, representation⟩, absent⟩
  refine ⟨setup, assignment, representation, absent, unfaithful, ?_⟩
  exact unfaithful_representation_refutes_faithfulness
    assignedButPhysicallyWrong
      .chargeCoordinate .electricCharge () () unfaithful

end Countermodels

end PhysicsLogic.Philosophy.MathematicsAndNature
