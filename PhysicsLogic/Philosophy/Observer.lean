/-!
# Physical Observers and Reference Frames

Physical observer status, consciousness, a reference frame, and a measuring
apparatus are not identified. This module gives physical observer roles and
frame representation separate relation families. Measurement apparatus and
record access remain in `Philosophy.Measurement` and
`Philosophy.Observability`.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.Observer

universe uSystem uTarget uInteraction uInformation uRegime
  uEntity uQuantity uPhysicalValue uCoordinateValue uFrame

/--
Physical observerhood requires only a physical-system relation and an
observer-role relation. It does not require a paper to classify consciousness.
-/
structure PhysicalObserverRoleContext
    (System : Type uSystem) (Regime : Type uRegime) where
  physicalSystemAt : System → Regime → Prop
  observerSystemAt : System → Regime → Prop

namespace PhysicalObserverRoleContext

variable {System : Type uSystem} {Regime : Type uRegime}

def PhysicalObserverAt
    (context : PhysicalObserverRoleContext System Regime)
    (observer : System) (regime : Regime) : Prop :=
  context.observerSystemAt observer regime ∧
    context.physicalSystemAt observer regime

def AllObserversPhysicalAt
    (context : PhysicalObserverRoleContext System Regime)
    (regime : Regime) : Prop :=
  ∀ observer,
    context.observerSystemAt observer regime →
      context.physicalSystemAt observer regime

def ObserverScopeInhabitedAt
    (context : PhysicalObserverRoleContext System Regime)
    (regime : Regime) : Prop :=
  ∃ observer, context.observerSystemAt observer regime

def NonvacuousAllObserversPhysicalAt
    (context : PhysicalObserverRoleContext System Regime)
    (regime : Regime) : Prop :=
  context.AllObserversPhysicalAt regime ∧
    context.ObserverScopeInhabitedAt regime

theorem nonvacuous_physical_observer_scope_exhibits_observer
    (context : PhysicalObserverRoleContext System Regime)
    (regime : Regime)
    (nonvacuous : context.NonvacuousAllObserversPhysicalAt regime) :
    ∃ observer, context.PhysicalObserverAt observer regime := by
  obtain ⟨observer, observerRole⟩ := nonvacuous.2
  exact ⟨observer, observerRole, nonvacuous.1 observer observerRole⟩

end PhysicalObserverRoleContext

/--
The stronger interface additionally classifies consciousness. Only papers
that actually supply that classification should instantiate this context.
-/
structure ObserverRoleContext
    (System : Type uSystem) (Regime : Type uRegime) where
  physicalSystemAt : System → Regime → Prop
  observerSystemAt : System → Regime → Prop
  consciousSystemAt : System → Regime → Prop

variable {System : Type uSystem} {Regime : Type uRegime}

/-- Forget consciousness without replacing an unspecified claim by falsehood. -/
def ObserverRoleContext.toPhysicalObserverRoleContext
    (context : ObserverRoleContext System Regime) :
    PhysicalObserverRoleContext System Regime where
  physicalSystemAt := context.physicalSystemAt
  observerSystemAt := context.observerSystemAt

def ObserverRoleContext.PhysicalObserverAt
    (context : ObserverRoleContext System Regime)
    (observer : System) (regime : Regime) : Prop :=
  context.toPhysicalObserverRoleContext.PhysicalObserverAt observer regime

def ObserverRoleContext.AllObserversPhysicalAt
    (context : ObserverRoleContext System Regime)
    (regime : Regime) : Prop :=
  context.toPhysicalObserverRoleContext.AllObserversPhysicalAt regime

def ObserverRoleContext.ObserverScopeInhabitedAt
    (context : ObserverRoleContext System Regime)
    (regime : Regime) : Prop :=
  context.toPhysicalObserverRoleContext.ObserverScopeInhabitedAt regime

/--
Every declared observer is physical and the observer role is occupied by at
least one actual system in the selected regime.
-/
def ObserverRoleContext.NonvacuousAllObserversPhysicalAt
    (context : ObserverRoleContext System Regime)
    (regime : Regime) : Prop :=
  context.toPhysicalObserverRoleContext.NonvacuousAllObserversPhysicalAt regime

/-- Reclassifying consciousness changes none of the four physical-role
predicates. This is a statement about the interface, not a claim about which
systems are conscious. The shared two-relation context owns their meanings. -/
theorem physical_observer_predicates_ignore_consciousness_reclassification
    (context : ObserverRoleContext System Regime)
    (conscious : System → Regime → Prop) (observer : System) (regime : Regime) :
    let changed := { context with consciousSystemAt := conscious }
    (changed.PhysicalObserverAt observer regime ↔ context.PhysicalObserverAt observer regime) ∧
      (changed.AllObserversPhysicalAt regime ↔ context.AllObserversPhysicalAt regime) ∧
      (changed.ObserverScopeInhabitedAt regime ↔ context.ObserverScopeInhabitedAt regime) ∧
      (changed.NonvacuousAllObserversPhysicalAt regime ↔ context.NonvacuousAllObserversPhysicalAt regime) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl, Iff.rfl⟩

def ObserverRoleContext.HasNonconsciousObserverAt
    (context : ObserverRoleContext System Regime)
    (regime : Regime) : Prop :=
  ∃ observer,
    context.observerSystemAt observer regime ∧
      context.physicalSystemAt observer regime ∧
        ¬context.consciousSystemAt observer regime

def ObserverRoleContext.AllObserversConsciousAt
    (context : ObserverRoleContext System Regime)
    (regime : Regime) : Prop :=
  ∀ observer,
    context.observerSystemAt observer regime →
      context.consciousSystemAt observer regime

theorem observer_role_and_physical_status_yield_physical_observer
    (context : ObserverRoleContext System Regime)
    (observer : System) (regime : Regime)
    (observerRole : context.observerSystemAt observer regime)
    (physical : context.physicalSystemAt observer regime) :
    context.PhysicalObserverAt observer regime :=
  ⟨observerRole, physical⟩

theorem all_observers_physical_and_inhabited_scope_form_nonvacuous_commitment
    (context : ObserverRoleContext System Regime)
    (regime : Regime)
    (allPhysical : context.AllObserversPhysicalAt regime)
    (inhabited : context.ObserverScopeInhabitedAt regime) :
    context.NonvacuousAllObserversPhysicalAt regime :=
  ⟨allPhysical, inhabited⟩

theorem nonvacuous_all_observers_physical_exhibits_physical_observer
    (context : ObserverRoleContext System Regime)
    (regime : Regime)
    (nonvacuous : context.NonvacuousAllObserversPhysicalAt regime) :
    ∃ observer, context.PhysicalObserverAt observer regime := by
  rcases nonvacuous.2 with ⟨observer, observerRole⟩
  exact ⟨observer, observerRole, nonvacuous.1 observer observerRole⟩

theorem all_observers_physical_with_nonconscious_witness_is_nonvacuous
    (context : ObserverRoleContext System Regime)
    (regime : Regime)
    (allPhysical : context.AllObserversPhysicalAt regime)
    (witness : context.HasNonconsciousObserverAt regime) :
    context.NonvacuousAllObserversPhysicalAt regime := by
  rcases witness with ⟨observer, observerRole, _physical, _notConscious⟩
  exact ⟨allPhysical, ⟨observer, observerRole⟩⟩

theorem nonconscious_physical_observer_refutes_all_observers_conscious
    (context : ObserverRoleContext System Regime)
    (regime : Regime)
    (witness : context.HasNonconsciousObserverAt regime) :
    ¬context.AllObserversConsciousAt regime := by
  intro allConscious
  obtain ⟨observer, observerRole, _physical, notConscious⟩ := witness
  exact notConscious (allConscious observer observerRole)

/-!
## Operational observer roles

`ObserverRoleContext` records a theory's classification of systems. The
following context is stronger: a physical system occupies an observer role
relative to a target only when a selected interaction produces information
that is available to that system about that target. Consciousness remains in
the separate classification context above rather than becoming unused payload
in the operational relation.
-/

structure OperationalObserverContext
    (System : Type uSystem) (Target : Type uTarget)
    (Interaction : Type uInteraction) (Information : Type uInformation)
    (Regime : Type uRegime) where
  physicalSystemAt : System → Regime → Prop
  interactsWithAt : Interaction → System → Target → Regime → Prop
  informationProducedByAt : Interaction → Information → Regime → Prop
  informationAvailableToAboutAt :
    Information → System → Target → Regime → Prop

variable
  {Target : Type uTarget} {Interaction : Type uInteraction}
  {Information : Type uInformation}

def OperationalObserverContext.OperationalObserverOfAt
    (context :
      OperationalObserverContext System Target Interaction Information Regime)
    (observer : System) (target : Target) (interaction : Interaction)
    (information : Information) (regime : Regime) : Prop :=
  context.physicalSystemAt observer regime ∧
    context.interactsWithAt interaction observer target regime ∧
      context.informationProducedByAt interaction information regime ∧
        context.informationAvailableToAboutAt
          information observer target regime

def OperationalObserverContext.HasOperationalObserverOfAt
    (context :
      OperationalObserverContext System Target Interaction Information Regime)
    (target : Target) (regime : Regime) : Prop :=
  ∃ observer interaction information,
    context.OperationalObserverOfAt
      observer target interaction information regime

theorem physical_interaction_with_recorded_information_yields_operational_observer
    (context :
      OperationalObserverContext System Target Interaction Information Regime)
    (observer : System) (target : Target) (interaction : Interaction)
    (information : Information) (regime : Regime)
    (physical : context.physicalSystemAt observer regime)
    (interactionOccurs :
      context.interactsWithAt interaction observer target regime)
    (produced :
      context.informationProducedByAt interaction information regime)
    (available :
      context.informationAvailableToAboutAt
        information observer target regime) :
    context.OperationalObserverOfAt
      observer target interaction information regime :=
  ⟨physical, interactionOccurs, produced, available⟩

theorem operational_observer_exposes_interaction_and_information
    (context :
      OperationalObserverContext System Target Interaction Information Regime)
    (observer : System) (target : Target) (interaction : Interaction)
    (information : Information) (regime : Regime)
    (role :
      context.OperationalObserverOfAt
        observer target interaction information regime) :
    context.interactsWithAt interaction observer target regime ∧
      context.informationProducedByAt interaction information regime ∧
        context.informationAvailableToAboutAt
          information observer target regime :=
  ⟨role.2.1, role.2.2.1, role.2.2.2⟩

structure FrameContext
    (Entity : Type uEntity) (Quantity : Type uQuantity)
    (PhysicalValue : Type uPhysicalValue)
    (CoordinateValue : Type uCoordinateValue) (Frame : Type uFrame) where
  physicalValue : Entity → Quantity → PhysicalValue → Prop
  coordinateValue : Frame → Entity → Quantity → CoordinateValue → Prop
  represents : Frame → PhysicalValue → CoordinateValue → Prop

variable
  {Entity : Type uEntity} {Quantity : Type uQuantity}
  {PhysicalValue : Type uPhysicalValue}
  {CoordinateValue : Type uCoordinateValue} {Frame : Type uFrame}

def FrameContext.FrameInvariantPhysicalValueAt
    (context :
      FrameContext Entity Quantity PhysicalValue CoordinateValue Frame)
    (entity : Entity) (quantity : Quantity) (value : PhysicalValue) : Prop :=
  context.physicalValue entity quantity value ∧
    ∀ frame coordinate,
      context.coordinateValue frame entity quantity coordinate →
        context.represents frame value coordinate

def FrameContext.CoordinateValueVaries
    (context :
      FrameContext Entity Quantity PhysicalValue CoordinateValue Frame)
    (entity : Entity) (quantity : Quantity) : Prop :=
  ∃ leftFrame rightFrame leftCoordinate rightCoordinate,
    context.coordinateValue leftFrame entity quantity leftCoordinate ∧
      context.coordinateValue rightFrame entity quantity rightCoordinate ∧
        leftCoordinate ≠ rightCoordinate

theorem coordinate_representation_preserves_the_named_physical_value
    (context :
      FrameContext Entity Quantity PhysicalValue CoordinateValue Frame)
    (entity : Entity) (quantity : Quantity) (value : PhysicalValue)
    (invariant :
      context.FrameInvariantPhysicalValueAt entity quantity value)
    (frame : Frame) (coordinate : CoordinateValue)
    (represented :
      context.coordinateValue frame entity quantity coordinate) :
    context.represents frame value coordinate :=
  invariant.2 frame coordinate represented

namespace Countermodels

inductive RoleSystem where
  | target
  | instrument
  | person
  | control
  | excluded
deriving DecidableEq

inductive RoleRegime where
  | selected
  | control
deriving DecidableEq

def physicallyPresentSystem (system : RoleSystem) : Prop :=
  system = .target \/ system = .instrument \/ system = .person \/
    system = .control

def noObserverRoles : ObserverRoleContext RoleSystem RoleRegime where
  physicalSystemAt
    | .target, .selected => True
    | .instrument, .selected => True
    | .control, .control => True
    | _, _ => False
  observerSystemAt
    | .control, .control => True
    | _, _ => False
  consciousSystemAt
    | .person, .selected => True
    | _, _ => False

theorem physical_systems_can_exist_without_an_occupied_observer_role :
    noObserverRoles.physicalSystemAt .target .selected /\
      noObserverRoles.physicalSystemAt .instrument .selected /\
        Not (noObserverRoles.ObserverScopeInhabitedAt .selected) := by
  refine ⟨trivial, trivial, ?_⟩
  rintro ⟨observer, observerRole⟩
  cases observer <;> exact observerRole

theorem universal_physical_observer_law_is_vacuous_without_observer_role :
    noObserverRoles.AllObserversPhysicalAt .selected ∧
      ¬noObserverRoles.ObserverScopeInhabitedAt .selected ∧
        ¬noObserverRoles.NonvacuousAllObserversPhysicalAt .selected := by
  have allPhysical : noObserverRoles.AllObserversPhysicalAt .selected := by
    intro observer observerRole
    cases observer <;>
      simp_all [ObserverRoleContext.toPhysicalObserverRoleContext, noObserverRoles]
  have noScope : ¬noObserverRoles.ObserverScopeInhabitedAt .selected := by
    rintro ⟨observer, observerRole⟩
    cases observer <;> exact observerRole
  exact ⟨allPhysical, noScope, fun nonvacuous => noScope nonvacuous.2⟩

def physicalObserverRoles : ObserverRoleContext RoleSystem RoleRegime where
  physicalSystemAt
    | .target, .selected => True
    | .instrument, .selected => True
    | .person, .selected => True
    | .control, .control => True
    | _, _ => False
  observerSystemAt
    | .instrument, .selected => True
    | .person, .selected => True
    | .control, .control => True
    | _, _ => False
  consciousSystemAt
    | .person, .selected => True
    | _, _ => False

/--
The same physical observer data support another completion in which the
instrument is conscious. A source that does not classify consciousness must
not choose either completion by default.
-/
def consciouslyCompletedPhysicalObserverRoles :
    ObserverRoleContext RoleSystem RoleRegime :=
  { physicalObserverRoles with
      consciousSystemAt := fun observer regime =>
        physicalObserverRoles.consciousSystemAt observer regime ∨
          (observer = .instrument ∧ regime = .selected) }

theorem identical_physical_observer_roles_allow_opposite_consciousness :
    consciouslyCompletedPhysicalObserverRoles.toPhysicalObserverRoleContext =
        physicalObserverRoles.toPhysicalObserverRoleContext ∧
      consciouslyCompletedPhysicalObserverRoles.consciousSystemAt
          .instrument .selected ∧
        ¬physicalObserverRoles.consciousSystemAt
            .instrument .selected ∧
          (physicalObserverRoles.toPhysicalObserverRoleContext
            |>.PhysicalObserverAt .instrument .selected) := by
  simp [consciouslyCompletedPhysicalObserverRoles,
    ObserverRoleContext.toPhysicalObserverRoleContext,
    PhysicalObserverRoleContext.PhysicalObserverAt, physicalObserverRoles]

theorem selected_roles_distinguish_targets_instruments_and_conscious_observers :
    physicalObserverRoles.physicalSystemAt .target .selected /\
      physicalObserverRoles.observerSystemAt .instrument .selected /\
        physicalObserverRoles.observerSystemAt .person .selected /\
          Not (physicalObserverRoles.observerSystemAt .target .selected) /\
            Not (physicalObserverRoles.consciousSystemAt
              .instrument .selected) /\
              physicalObserverRoles.consciousSystemAt .person .selected := by
  simp [physicalObserverRoles]

theorem every_selected_observer_is_physical :
    physicalObserverRoles.AllObserversPhysicalAt .selected := by
  intro observer observerRole
  cases observer <;>
    simp_all [ObserverRoleContext.toPhysicalObserverRoleContext, physicalObserverRoles]

theorem instrument_is_nonconscious_physical_observer :
    physicalObserverRoles.HasNonconsciousObserverAt .selected := by
  exact ⟨.instrument, trivial, trivial, id⟩

theorem selected_observer_scope_realizes_nonvacuous_physical_observer_commitment :
    physicalObserverRoles.NonvacuousAllObserversPhysicalAt .selected :=
  all_observers_physical_with_nonconscious_witness_is_nonvacuous
    physicalObserverRoles .selected every_selected_observer_is_physical
      instrument_is_nonconscious_physical_observer

theorem physical_observer_role_does_not_require_consciousness :
    physicalObserverRoles.AllObserversPhysicalAt .selected ∧
      physicalObserverRoles.HasNonconsciousObserverAt .selected ∧
        ¬physicalObserverRoles.AllObserversConsciousAt .selected :=
  ⟨every_selected_observer_is_physical,
    instrument_is_nonconscious_physical_observer,
    nonconscious_physical_observer_refutes_all_observers_conscious
      physicalObserverRoles .selected
        instrument_is_nonconscious_physical_observer⟩

theorem physical_system_need_not_occupy_observer_role :
    physicalObserverRoles.physicalSystemAt .target .selected ∧
      ¬physicalObserverRoles.observerSystemAt .target .selected := by
  simp [physicalObserverRoles]

inductive RoleInteraction where
  | observe
  | idle
  | control
deriving DecidableEq

inductive RoleInformation where
  | record
  | unrelatedRecord
  | control
deriving DecidableEq

def operationalObserverRoles :
    OperationalObserverContext
      RoleSystem RoleSystem RoleInteraction RoleInformation RoleRegime where
  physicalSystemAt
    | .target, .selected => True
    | .instrument, .selected => True
    | .person, .selected => True
    | .control, .control => True
    | _, _ => False
  interactsWithAt
    | .observe, .instrument, .target, .selected => True
    | .idle, .instrument, .target, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  informationProducedByAt
    | .observe, .record, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  informationAvailableToAboutAt
    | .record, .instrument, .target, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False

theorem operational_observer_distinguishes_interactions_and_records :
    operationalObserverRoles.interactsWithAt
        .observe .instrument .target .selected /\
      operationalObserverRoles.interactsWithAt
          .idle .instrument .target .selected /\
        operationalObserverRoles.informationProducedByAt
            .observe .record .selected /\
          Not (operationalObserverRoles.informationProducedByAt
            .idle .record .selected) /\
            Not (operationalObserverRoles.informationProducedByAt
              .observe .unrelatedRecord .selected) := by
  simp [operationalObserverRoles]

theorem instrument_operationally_observes_target :
    operationalObserverRoles.OperationalObserverOfAt
      .instrument .target .observe .record .selected :=
  ⟨trivial, trivial, trivial, trivial⟩

theorem interaction_and_stored_information_do_not_by_themselves_make_observation :
    operationalObserverRoles.interactsWithAt
        .idle .instrument .target .selected ∧
      operationalObserverRoles.informationAvailableToAboutAt
        .record .instrument .target .selected ∧
      ¬∃ information,
        operationalObserverRoles.OperationalObserverOfAt
          .instrument .target .idle information .selected := by
  refine ⟨trivial, trivial, ?_⟩
  rintro ⟨information, role⟩
  cases information <;> exact role.2.2.1

theorem declared_physical_observer_status_does_not_supply_operational_role :
    physicalObserverRoles.PhysicalObserverAt .person .selected ∧
      ¬∃ interaction information,
        operationalObserverRoles.OperationalObserverOfAt
          .person .target interaction information .selected := by
  constructor
  · exact ⟨trivial, trivial⟩
  · rintro ⟨interaction, information, role⟩
    cases interaction <;> exact role.2.1

inductive TestFrame where
  | left
  | right
deriving DecidableEq

inductive Coordinate where
  | zero
  | one
deriving DecidableEq

inductive FrameEntity where
  | targetParticle
  | referenceParticle
deriving DecidableEq

inductive FrameQuantity where
  | position
  | energy
deriving DecidableEq

inductive FramePhysicalValue where
  | invariantSeparation
  | alternativeSeparation
deriving DecidableEq

def frameDependentCoordinates :
    FrameContext
      FrameEntity FrameQuantity FramePhysicalValue Coordinate TestFrame where
  physicalValue := fun entity quantity value =>
    entity = .targetParticle /\ quantity = .position /\
      value = .invariantSeparation
  coordinateValue := fun frame entity quantity coordinate =>
    entity = .targetParticle /\ quantity = .position /\
      ((frame = .left /\ coordinate = .zero) \/
        (frame = .right /\ coordinate = .one))
  represents := fun frame value coordinate =>
    value = .invariantSeparation /\
      ((frame = .left /\ coordinate = .zero) \/
        (frame = .right /\ coordinate = .one))

theorem frame_representation_distinguishes_entities_values_and_coordinates :
    frameDependentCoordinates.physicalValue
        .targetParticle .position .invariantSeparation /\
      Not (frameDependentCoordinates.physicalValue
        .referenceParticle .position .invariantSeparation) /\
        Not (frameDependentCoordinates.physicalValue
          .targetParticle .position .alternativeSeparation) /\
          frameDependentCoordinates.coordinateValue
              .left .targetParticle .position .zero /\
            frameDependentCoordinates.coordinateValue
                .right .targetParticle .position .one /\
              Not (frameDependentCoordinates.represents
                .left .invariantSeparation .one) /\
                Not (frameDependentCoordinates.represents
                  .right .invariantSeparation .zero) := by
  simp [frameDependentCoordinates]

theorem physical_value_is_frame_invariant :
    frameDependentCoordinates.FrameInvariantPhysicalValueAt
      .targetParticle .position .invariantSeparation := by
  constructor
  · exact ⟨rfl, rfl, rfl⟩
  · intro frame coordinate represented
    exact ⟨rfl, represented.2.2⟩

theorem coordinates_vary_by_frame :
    frameDependentCoordinates.CoordinateValueVaries
      .targetParticle .position := by
  refine
    ⟨.left, .right, .zero, .one,
      ⟨rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩,
      ⟨rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
  intro equality
  cases equality

theorem observer_independent_value_can_have_frame_dependent_coordinates :
    frameDependentCoordinates.FrameInvariantPhysicalValueAt
        .targetParticle .position .invariantSeparation ∧
      frameDependentCoordinates.CoordinateValueVaries
        .targetParticle .position :=
  ⟨physical_value_is_frame_invariant, coordinates_vary_by_frame⟩

def frameOnlyOperationalContext :
    OperationalObserverContext
      TestFrame FrameEntity RoleInteraction RoleInformation RoleRegime where
  physicalSystemAt
    | .left, .selected => True
    | .right, .selected => True
    | .right, .control => True
    | _, _ => False
  interactsWithAt
    | .idle, .left, .referenceParticle, .selected => True
    | .control, .right, .referenceParticle, .control => True
    | _, _, _, _ => False
  informationProducedByAt
    | .observe, .record, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  informationAvailableToAboutAt
    | .record, .right, .targetParticle, .selected => True
    | .control, .right, .referenceParticle, .control => True
    | _, _, _, _ => False

theorem frame_has_physical_presence_without_target_observer_agency :
    frameOnlyOperationalContext.physicalSystemAt .left .selected /\
      frameOnlyOperationalContext.interactsWithAt
          .idle .left .referenceParticle .selected /\
        Not (frameOnlyOperationalContext.HasOperationalObserverOfAt
          .targetParticle .selected) := by
  refine ⟨trivial, trivial, ?_⟩
  rintro ⟨observer, interaction, information, role⟩
  cases observer <;> cases interaction <;> exact role.2.1

theorem coordinate_frame_representation_does_not_supply_observer_agency :
    frameDependentCoordinates.FrameInvariantPhysicalValueAt
        .targetParticle .position .invariantSeparation ∧
        frameDependentCoordinates.CoordinateValueVaries
          .targetParticle .position ∧
        ¬frameOnlyOperationalContext.HasOperationalObserverOfAt
          .targetParticle .selected := by
  refine
    ⟨physical_value_is_frame_invariant, coordinates_vary_by_frame, ?_⟩
  rintro ⟨observer, interaction, information, role⟩
  cases observer <;> cases interaction <;> exact role.2.1

theorem observer_roles_distinguish_regimes_operational_records_and_control_observers :
    noObserverRoles.ObserverScopeInhabitedAt .control ∧
      physicalObserverRoles.NonvacuousAllObserversPhysicalAt .control ∧
        operationalObserverRoles.OperationalObserverOfAt
            .control .control .control .control .control ∧
          frameOnlyOperationalContext.HasOperationalObserverOfAt
              .referenceParticle .control ∧
            ¬frameOnlyOperationalContext.HasOperationalObserverOfAt
              .targetParticle .selected := by
  refine ⟨⟨.control, trivial⟩, ?_,
    ⟨trivial, trivial, trivial, trivial⟩,
    ⟨.right, .control, .control, trivial, trivial, trivial, trivial⟩,
    frame_has_physical_presence_without_target_observer_agency.2.2⟩
  constructor
  · intro observer role
    cases observer <;> exact role
  · exact ⟨.control, trivial⟩

end Countermodels

end PhysicsLogic.Philosophy.Observer
