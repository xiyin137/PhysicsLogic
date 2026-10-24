import PhysicsLogic.Philosophy.Observer

open PhysicsLogic.Philosophy.Observer

universe u v
variable {System : Type u} {Regime : Type v}

example : forall (context : PhysicalObserverRoleContext System Regime) (regime : Regime),
    context.NonvacuousAllObserversPhysicalAt regime ->
      exists observer, context.PhysicalObserverAt observer regime :=
  PhysicalObserverRoleContext.nonvacuous_physical_observer_scope_exhibits_observer

example : forall (context : ObserverRoleContext System Regime)
    (conscious : System -> Regime -> Prop) (observer : System) (regime : Regime),
    let changed := { context with consciousSystemAt := conscious }
    (changed.PhysicalObserverAt observer regime <-> context.PhysicalObserverAt observer regime) /\
      (changed.AllObserversPhysicalAt regime <-> context.AllObserversPhysicalAt regime) /\
      (changed.ObserverScopeInhabitedAt regime <-> context.ObserverScopeInhabitedAt regime) /\
      (changed.NonvacuousAllObserversPhysicalAt regime <-> context.NonvacuousAllObserversPhysicalAt regime) :=
  physical_observer_predicates_ignore_consciousness_reclassification

open Countermodels

example : noObserverRoles.AllObserversPhysicalAt .selected /\
    Not (noObserverRoles.ObserverScopeInhabitedAt .selected) /\
    Not (noObserverRoles.NonvacuousAllObserversPhysicalAt .selected) :=
  universal_physical_observer_law_is_vacuous_without_observer_role

example : consciouslyCompletedPhysicalObserverRoles.toPhysicalObserverRoleContext =
      physicalObserverRoles.toPhysicalObserverRoleContext /\
    consciouslyCompletedPhysicalObserverRoles.consciousSystemAt .instrument .selected /\
    Not (physicalObserverRoles.consciousSystemAt .instrument .selected) /\
    physicalObserverRoles.toPhysicalObserverRoleContext.PhysicalObserverAt .instrument .selected :=
  identical_physical_observer_roles_allow_opposite_consciousness

example : operationalObserverRoles.OperationalObserverOfAt .instrument .target .observe .record .selected :=
  instrument_operationally_observes_target

example : physicalObserverRoles.PhysicalObserverAt .person .selected /\
    Not (exists interaction information,
      operationalObserverRoles.OperationalObserverOfAt .person .target interaction information .selected) :=
  declared_physical_observer_status_does_not_supply_operational_role

example : operationalObserverRoles.interactsWithAt .idle .instrument .target .selected /\
    operationalObserverRoles.informationAvailableToAboutAt .record .instrument .target .selected /\
    Not (exists information,
      operationalObserverRoles.OperationalObserverOfAt .instrument .target .idle information .selected) :=
  interaction_and_stored_information_do_not_by_themselves_make_observation

#print axioms physical_observer_predicates_ignore_consciousness_reclassification
