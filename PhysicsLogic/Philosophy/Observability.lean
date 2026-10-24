/-!
# Observability, Measurement, and Observer Roles

System-scoped observable availability, operational accessibility, physical
existence, and frame-relative representation are independent relations unless
a bridge principle connects them.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.Observability

universe u v w x y z

/--
A deliberately weak statement that a quantity is available on a selected
system in a selected regime.  It does not name an observer, procedure,
apparatus, prediction, or physical-existence claim.  Papers that supply those
stronger roles should use the corresponding contexts below and may project to
this weaker relation only when that loss of information is intended.
-/
structure ObservableAvailabilityContext
    (System : Type u) (Quantity : Type v) (Regime : Type w) where
  availableOn : Quantity → System → Regime → Prop

structure OperationalAccessContext
    (System : Type u) (Quantity : Type v) (Procedure : Type w)
    (Apparatus : Type x) (Agent : Type y) (Regime : Type z) where
  procedureMeasures : Procedure → Quantity → System → Regime → Prop
  apparatusImplements : Apparatus → Procedure → Regime → Prop
  accessibleTo : Agent → Apparatus → Regime → Prop

structure MeasurementPerformanceContext
    (System : Type u) (Quantity : Type v) (Procedure : Type w)
    (Agent : Type x) (Regime : Type y) where
  procedureMeasures : Procedure → Quantity → System → Regime → Prop
  procedurePerformedBy : Agent → Procedure → System → Regime → Prop

structure PhysicalExistenceContext
    (System : Type u) (Quantity : Type v) (Regime : Type w) where
  physicallyExistsFor : Quantity → System → Regime → Prop

def OperationalAccessContext.OperationallyAccessible
    {System : Type u} {Quantity : Type v} {Procedure : Type w}
    {Apparatus : Type x} {Agent : Type y} {Regime : Type z}
    (context :
      OperationalAccessContext
        System Quantity Procedure Apparatus Agent Regime)
    (agent : Agent) (quantity : Quantity) (system : System)
    (regime : Regime) : Prop :=
  ∃ procedure apparatus,
    context.procedureMeasures procedure quantity system regime ∧
      context.apparatusImplements apparatus procedure regime ∧
        context.accessibleTo agent apparatus regime

def ObservableAvailabilityContext.AvailableSectorAt
    {System : Type u} {Quantity : Type v} {Regime : Type w}
    (context : ObservableAvailabilityContext System Quantity Regime)
    (system : System) (regime : Regime)
    (sector : Quantity → Prop) : Prop :=
  ∀ quantity,
    sector quantity →
      context.availableOn quantity system regime

/--
Availability of a selected sector is substantive only when the sector contains
an actual available quantity.  The universal clause alone is intentionally
kept as a weaker, potentially vacuous relation.
-/
def ObservableAvailabilityContext.NonvacuousAvailableSectorAt
    {System : Type u} {Quantity : Type v} {Regime : Type w}
    (context : ObservableAvailabilityContext System Quantity Regime)
    (system : System) (regime : Regime)
    (sector : Quantity → Prop) : Prop :=
  (∃ quantity, sector quantity) ∧
    context.AvailableSectorAt system regime sector

theorem nonvacuous_availability_iff_inhabited_and_available
    {System : Type u} {Quantity : Type v} {Regime : Type w}
    (context : ObservableAvailabilityContext System Quantity Regime)
    (system : System) (regime : Regime) (sector : Quantity → Prop) :
    context.NonvacuousAvailableSectorAt system regime sector ↔
      (∃ quantity, sector quantity ∧ context.availableOn quantity system regime) ∧
        (∀ quantity, sector quantity → context.availableOn quantity system regime) := by
  constructor
  · rintro ⟨⟨quantity, selected⟩, available⟩
    exact ⟨⟨quantity, selected, available quantity selected⟩, available⟩
  · rintro ⟨⟨quantity, selected, _⟩, available⟩
    exact ⟨⟨quantity, selected⟩, available⟩

theorem nonvacuous_available_sector_contains_available_quantity
    {System : Type u} {Quantity : Type v} {Regime : Type w}
    (context : ObservableAvailabilityContext System Quantity Regime)
    (system : System) (regime : Regime)
    (sector : Quantity → Prop)
    (available : context.NonvacuousAvailableSectorAt system regime sector) :
    ∃ quantity,
      sector quantity ∧
        context.availableOn quantity system regime := by
  obtain ⟨quantity, selected⟩ := available.1
  exact ⟨quantity, selected, available.2 quantity selected⟩

/--
Fixing an agent turns operational access into weak system-scoped
availability.  This is a forgetful projection: it does not provide a converse
from a bare availability claim back to a procedure or apparatus.
-/
def OperationalAccessContext.toObservableAvailabilityContext
    {System : Type u} {Quantity : Type v} {Procedure : Type w}
    {Apparatus : Type x} {Agent : Type y} {Regime : Type z}
    (context :
      OperationalAccessContext
        System Quantity Procedure Apparatus Agent Regime)
    (agent : Agent) :
    ObservableAvailabilityContext System Quantity Regime where
  availableOn := fun quantity system regime =>
    context.OperationallyAccessible agent quantity system regime

theorem operational_access_projection_is_exact
    {System : Type u} {Quantity : Type v} {Procedure : Type w}
    {Apparatus : Type x} {Agent : Type y} {Regime : Type z}
    (context :
      OperationalAccessContext
        System Quantity Procedure Apparatus Agent Regime)
    (agent : Agent) (quantity : Quantity) (system : System)
    (regime : Regime) :
    ((context.toObservableAvailabilityContext agent)
        |>.availableOn quantity system regime) ↔
      context.OperationallyAccessible agent quantity system regime :=
  Iff.rfl

theorem operational_access_establishes_nonvacuous_singleton_availability
    {System : Type u} {Quantity : Type v} {Procedure : Type w}
    {Apparatus : Type x} {Agent : Type y} {Regime : Type z}
    (context :
      OperationalAccessContext
        System Quantity Procedure Apparatus Agent Regime)
    (agent : Agent) (quantity : Quantity) (system : System)
    (regime : Regime)
    (accessible :
      context.OperationallyAccessible agent quantity system regime) :
    (context.toObservableAvailabilityContext agent)
      |>.NonvacuousAvailableSectorAt
        system regime (fun candidate => candidate = quantity) := by
  constructor
  · exact ⟨quantity, rfl⟩
  · intro candidate selected
    subst candidate
    exact accessible

/--
An actual measurement is a performed procedure that is directed at the
selected quantity of the selected system. Availability of some apparatus is
not part of this definition; connecting performance to operational support is
a separate bridge below.
-/
def MeasurementPerformanceContext.MeasurementPerformedAt
    {System : Type u} {Quantity : Type v} {Procedure : Type w}
    {Agent : Type x} {Regime : Type y}
    (context :
      MeasurementPerformanceContext System Quantity Procedure Agent Regime)
    (agent : Agent) (quantity : Quantity) (system : System)
    (regime : Regime) : Prop :=
  ∃ procedure,
    context.procedureMeasures procedure quantity system regime ∧
      context.procedurePerformedBy agent procedure system regime

def PhysicalExistenceContext.ObserverIndependentExistence
    {System : Type u} {Quantity : Type v} {Regime : Type w}
    (context : PhysicalExistenceContext System Quantity Regime)
    (quantity : Quantity) (system : System) (regime : Regime) : Prop :=
  context.physicallyExistsFor quantity system regime

/-! ## Procedure-grounded physical meaning -/

/--
Neutral semantics for claims that a physical concept receives its meaning
through a specified procedure. Physical meaning and procedure specification
are separate relations; either direction between them requires an explicit
principle.
-/
structure OperationalMeaningContext
    (Concept : Type u) (Procedure : Type v) (System : Type w)
    (Regime : Type x) where
  hasPhysicalMeaningAt : Concept → System → Regime → Prop
  procedureSpecifiedForAt : Procedure → Concept → System → Regime → Prop

def OperationalMeaningContext.ProcedureGroundedMeaningAt
    {Concept : Type u} {Procedure : Type v} {System : Type w}
    {Regime : Type x}
    (context : OperationalMeaningContext Concept Procedure System Regime)
    (concept : Concept) (system : System) (regime : Regime) : Prop :=
  context.hasPhysicalMeaningAt concept system regime ∧
    ∃ procedure,
      context.procedureSpecifiedForAt procedure concept system regime

def OperationalMeaningContext.MeaningRequiresSpecifiedProcedure
    {Concept : Type u} {Procedure : Type v} {System : Type w}
    {Regime : Type x}
    (context : OperationalMeaningContext Concept Procedure System Regime) :
    Prop :=
  ∀ concept system regime,
    context.hasPhysicalMeaningAt concept system regime →
      ∃ procedure,
        context.procedureSpecifiedForAt procedure concept system regime

def OperationalMeaningContext.SpecifiedProcedureGroundsMeaning
    {Concept : Type u} {Procedure : Type v} {System : Type w}
    {Regime : Type x}
    (context : OperationalMeaningContext Concept Procedure System Regime) :
    Prop :=
  ∀ procedure concept system regime,
    context.procedureSpecifiedForAt procedure concept system regime →
      context.hasPhysicalMeaningAt concept system regime

theorem meaning_and_necessity_establish_procedure_grounding
    {Concept : Type u} {Procedure : Type v} {System : Type w}
    {Regime : Type x}
    (context : OperationalMeaningContext Concept Procedure System Regime)
    (concept : Concept) (system : System) (regime : Regime)
    (meaning : context.hasPhysicalMeaningAt concept system regime)
    (necessity : context.MeaningRequiresSpecifiedProcedure) :
    context.ProcedureGroundedMeaningAt concept system regime :=
  ⟨meaning, necessity concept system regime meaning⟩

theorem physical_meaning_iff_specified_procedure_through_both_bridges
    {Concept : Type u} {Procedure : Type v} {System : Type w}
    {Regime : Type x}
    (context : OperationalMeaningContext Concept Procedure System Regime)
    (necessity : context.MeaningRequiresSpecifiedProcedure)
    (grounding : context.SpecifiedProcedureGroundsMeaning)
    (concept : Concept) (system : System) (regime : Regime) :
    context.hasPhysicalMeaningAt concept system regime ↔
      ∃ procedure,
        context.procedureSpecifiedForAt procedure concept system regime := by
  constructor
  · exact necessity concept system regime
  · rintro ⟨procedure, specified⟩
    exact grounding procedure concept system regime specified

namespace Countermodels

inductive Agent where
  | inside
  | outside
deriving DecidableEq

inductive MeasurementSystem where
  | selected
  | control
  | inaccessible
deriving DecidableEq

inductive MeasurementRegime where
  | selected
  | control
deriving DecidableEq

inductive ObservableQuantity where
  | resonanceFrequency
  | backgroundTemperature
deriving DecidableEq

inductive MeasurementProcedure where
  | spectroscopicScan
  | radiometricScan
deriving DecidableEq

inductive Apparatus where
  | spectrometer
  | radiometer
deriving DecidableEq

def procedureMeasuresQuantity
    (procedure : MeasurementProcedure) (quantity : ObservableQuantity) : Prop :=
  (procedure = .spectroscopicScan /\ quantity = .resonanceFrequency) \/
    (procedure = .radiometricScan /\ quantity = .backgroundTemperature)

def apparatusImplementsProcedure
    (apparatus : Apparatus) (procedure : MeasurementProcedure) : Prop :=
  (apparatus = .spectrometer /\ procedure = .spectroscopicScan) \/
    (apparatus = .radiometer /\ procedure = .radiometricScan)

def quantityBelongsToSystemAt :
    ObservableQuantity → MeasurementSystem → MeasurementRegime → Prop
  | .resonanceFrequency, .selected, .selected => True
  | .backgroundTemperature, .control, .control => True
  | _, _, _ => False

def observerRelativeAccess :
    OperationalAccessContext
      MeasurementSystem ObservableQuantity MeasurementProcedure Apparatus Agent
        MeasurementRegime where
  procedureMeasures := fun procedure quantity system regime =>
    procedureMeasuresQuantity procedure quantity ∧
      quantityBelongsToSystemAt quantity system regime
  apparatusImplements := fun apparatus procedure _ =>
    apparatusImplementsProcedure apparatus procedure
  accessibleTo := fun agent apparatus regime =>
    match agent, apparatus, regime with
    | .inside, .spectrometer, .selected => True
    | .inside, .radiometer, .control => True
    | _, _, _ => False

def noMeasurementPerformance :
    MeasurementPerformanceContext
      MeasurementSystem ObservableQuantity MeasurementProcedure Agent
        MeasurementRegime where
  procedureMeasures := fun procedure quantity system regime =>
    procedureMeasuresQuantity procedure quantity ∧
      quantityBelongsToSystemAt quantity system regime
  procedurePerformedBy := fun agent procedure system regime =>
    match agent, procedure, system, regime with
    | .inside, .radiometricScan, .control, .control => True
    | _, _, _, _ => False

theorem selected_operational_access_distinguishes_quantities_and_observers :
    observerRelativeAccess.OperationallyAccessible
        .inside .resonanceFrequency .selected .selected /\
      Not (observerRelativeAccess.OperationallyAccessible
        .inside .backgroundTemperature .selected .selected) /\
        Not (observerRelativeAccess.OperationallyAccessible
          .outside .resonanceFrequency .selected .selected) := by
  simp [OperationalAccessContext.OperationallyAccessible,
    observerRelativeAccess, procedureMeasuresQuantity,
    apparatusImplementsProcedure, quantityBelongsToSystemAt]

theorem operational_access_does_not_imply_measurement_performance :
    observerRelativeAccess.OperationallyAccessible
        .inside .resonanceFrequency .selected .selected ∧
      ¬noMeasurementPerformance.MeasurementPerformedAt
        .inside .resonanceFrequency .selected .selected := by
  simp [OperationalAccessContext.OperationallyAccessible,
    MeasurementPerformanceContext.MeasurementPerformedAt,
    observerRelativeAccess, noMeasurementPerformance,
    procedureMeasuresQuantity, apparatusImplementsProcedure,
    quantityBelongsToSystemAt]

def inaccessibleApparatus :
    OperationalAccessContext
      MeasurementSystem ObservableQuantity MeasurementProcedure Apparatus Agent
        MeasurementRegime where
  procedureMeasures := fun procedure quantity system regime =>
    procedureMeasuresQuantity procedure quantity ∧
      quantityBelongsToSystemAt quantity system regime
  apparatusImplements := fun apparatus procedure _ =>
    apparatusImplementsProcedure apparatus procedure
  accessibleTo := fun agent apparatus regime =>
    match agent, apparatus, regime with
    | .inside, .radiometer, .selected => True
    | .inside, .radiometer, .control => True
    | _, _, _ => False

def systemScopedAvailability :
    ObservableAvailabilityContext
      MeasurementSystem ObservableQuantity MeasurementRegime where
  availableOn := quantityBelongsToSystemAt

def selectedResonanceSector : ObservableQuantity → Prop :=
  fun quantity => quantity = .resonanceFrequency

def emptyAvailableSector : ObservableQuantity → Prop :=
  fun _ => False

theorem selected_available_sector_is_nonvacuous :
    systemScopedAvailability.NonvacuousAvailableSectorAt
      .selected .selected selectedResonanceSector := by
  constructor
  · exact ⟨.resonanceFrequency, rfl⟩
  · intro quantity selected
    cases quantity with
    | resonanceFrequency => exact trivial
    | backgroundTemperature => cases selected

theorem universal_availability_can_hold_on_empty_sector_without_nonvacuous_availability :
    systemScopedAvailability.AvailableSectorAt
        .selected .selected emptyAvailableSector ∧
      ¬systemScopedAvailability.NonvacuousAvailableSectorAt
        .selected .selected emptyAvailableSector := by
  constructor
  · intro quantity selected
    exact False.elim selected
  · intro nonvacuous
    obtain ⟨quantity, selected⟩ := nonvacuous.1
    exact selected

theorem bare_availability_does_not_supply_operational_access :
    systemScopedAvailability.availableOn
        .resonanceFrequency .selected .selected ∧
      ¬inaccessibleApparatus.OperationallyAccessible
        .inside .resonanceFrequency .selected .selected := by
  simp [systemScopedAvailability, quantityBelongsToSystemAt,
    OperationalAccessContext.OperationallyAccessible,
    inaccessibleApparatus, procedureMeasuresQuantity,
    apparatusImplementsProcedure]

def performedMeasurement :
    MeasurementPerformanceContext
      MeasurementSystem ObservableQuantity MeasurementProcedure Agent
        MeasurementRegime where
  procedureMeasures := fun procedure quantity system regime =>
    procedureMeasuresQuantity procedure quantity ∧
      quantityBelongsToSystemAt quantity system regime
  procedurePerformedBy := fun agent procedure system regime =>
    match agent, procedure, system, regime with
    | .inside, .spectroscopicScan, .selected, .selected => True
    | .inside, .radiometricScan, .control, .control => True
    | _, _, _, _ => False

theorem measurement_performance_does_not_imply_operational_access :
    performedMeasurement.MeasurementPerformedAt
        .inside .resonanceFrequency .selected .selected ∧
      ¬inaccessibleApparatus.OperationallyAccessible
        .inside .resonanceFrequency .selected .selected := by
  simp [MeasurementPerformanceContext.MeasurementPerformedAt,
    OperationalAccessContext.OperationallyAccessible, performedMeasurement,
    inaccessibleApparatus, procedureMeasuresQuantity,
    apparatusImplementsProcedure, quantityBelongsToSystemAt]

def accessibleQuantity :
    OperationalAccessContext
      MeasurementSystem ObservableQuantity MeasurementProcedure Apparatus Agent
        MeasurementRegime :=
  observerRelativeAccess

def absentPhysicalQuantity :
    PhysicalExistenceContext
      MeasurementSystem ObservableQuantity MeasurementRegime where
  physicallyExistsFor := fun quantity system regime =>
    match quantity, system, regime with
    | .backgroundTemperature, .selected, .selected => True
    | .backgroundTemperature, .control, .control => True
    | _, _, _ => False

theorem bare_availability_does_not_establish_physical_existence :
    systemScopedAvailability.availableOn
        .resonanceFrequency .selected .selected ∧
      ¬absentPhysicalQuantity.ObserverIndependentExistence
        .resonanceFrequency .selected .selected := by
  simp [systemScopedAvailability, quantityBelongsToSystemAt,
    PhysicalExistenceContext.ObserverIndependentExistence,
    absentPhysicalQuantity]

theorem operational_access_does_not_establish_physical_existence :
    accessibleQuantity.OperationallyAccessible
        .inside .resonanceFrequency .selected .selected ∧
      ¬absentPhysicalQuantity.ObserverIndependentExistence
        .resonanceFrequency .selected .selected := by
  simp [OperationalAccessContext.OperationallyAccessible,
    PhysicalExistenceContext.ObserverIndependentExistence,
    accessibleQuantity, observerRelativeAccess, absentPhysicalQuantity,
    procedureMeasuresQuantity, apparatusImplementsProcedure,
    quantityBelongsToSystemAt]

def existingPhysicalQuantity :
    PhysicalExistenceContext
      MeasurementSystem ObservableQuantity MeasurementRegime where
  physicallyExistsFor := quantityBelongsToSystemAt

theorem selected_physical_existence_distinguishes_observable_quantities :
    existingPhysicalQuantity.ObserverIndependentExistence
        .resonanceFrequency .selected .selected /\
      Not (existingPhysicalQuantity.ObserverIndependentExistence
        .backgroundTemperature .selected .selected) := by
  simp [PhysicalExistenceContext.ObserverIndependentExistence,
    existingPhysicalQuantity, quantityBelongsToSystemAt]

theorem physical_existence_does_not_establish_access_or_performance :
    existingPhysicalQuantity.ObserverIndependentExistence
        .resonanceFrequency .selected .selected ∧
      ¬inaccessibleApparatus.OperationallyAccessible
          .inside .resonanceFrequency .selected .selected ∧
        ¬noMeasurementPerformance.MeasurementPerformedAt
          .inside .resonanceFrequency .selected .selected := by
  simp [PhysicalExistenceContext.ObserverIndependentExistence,
    OperationalAccessContext.OperationallyAccessible,
    MeasurementPerformanceContext.MeasurementPerformedAt,
    existingPhysicalQuantity, inaccessibleApparatus,
    noMeasurementPerformance, procedureMeasuresQuantity,
    apparatusImplementsProcedure, quantityBelongsToSystemAt]

inductive ScopedSystem where
  | accessible
  | inaccessible
deriving DecidableEq

def systemScopedAccess :
    OperationalAccessContext
      ScopedSystem ObservableQuantity MeasurementProcedure Apparatus Agent
        MeasurementRegime
    where
  procedureMeasures := fun procedure quantity system regime =>
    system = .accessible ∧ procedureMeasuresQuantity procedure quantity ∧
      match quantity, regime with
      | .resonanceFrequency, .selected => True
      | .backgroundTemperature, .control => True
      | _, _ => False
  apparatusImplements := fun apparatus procedure _ =>
    apparatusImplementsProcedure apparatus procedure
  accessibleTo := fun agent apparatus regime =>
    match agent, apparatus, regime with
    | .inside, .spectrometer, .selected => True
    | .inside, .radiometer, .control => True
    | _, _, _ => False

theorem access_to_one_system_does_not_imply_access_to_another :
    systemScopedAccess.OperationallyAccessible
        .inside .resonanceFrequency .accessible .selected ∧
      ¬systemScopedAccess.OperationallyAccessible
        .inside .resonanceFrequency .inaccessible .selected := by
  simp [OperationalAccessContext.OperationallyAccessible,
    systemScopedAccess, procedureMeasuresQuantity,
    apparatusImplementsProcedure]

def meaningWithoutProcedure :
    OperationalMeaningContext
      ObservableQuantity MeasurementProcedure MeasurementSystem
        MeasurementRegime where
  hasPhysicalMeaningAt := fun quantity system regime =>
    match quantity, system, regime with
    | .resonanceFrequency, .selected, .selected => True
    | .backgroundTemperature, .control, .control => True
    | _, _, _ => False
  procedureSpecifiedForAt := fun procedure quantity system regime =>
    match procedure, quantity, system, regime with
    | .radiometricScan, .backgroundTemperature, .control, .control => True
    | _, _, _, _ => False

theorem physical_meaning_does_not_by_itself_supply_a_procedure :
    meaningWithoutProcedure.hasPhysicalMeaningAt
        .resonanceFrequency .selected .selected ∧
      ¬∃ procedure,
        meaningWithoutProcedure.procedureSpecifiedForAt
          procedure .resonanceFrequency .selected .selected := by
  simp [meaningWithoutProcedure]

def procedureWithoutMeaning :
    OperationalMeaningContext
      ObservableQuantity MeasurementProcedure MeasurementSystem
        MeasurementRegime where
  hasPhysicalMeaningAt := fun quantity system regime =>
    match quantity, system, regime with
    | .backgroundTemperature, .control, .control => True
    | _, _, _ => False
  procedureSpecifiedForAt := fun procedure quantity system regime =>
    match procedure, quantity, system, regime with
    | .spectroscopicScan, .resonanceFrequency, .selected, .selected => True
    | .radiometricScan, .backgroundTemperature, .control, .control => True
    | _, _, _, _ => False

theorem a_named_procedure_does_not_by_itself_establish_physical_meaning :
    (∃ procedure,
        procedureWithoutMeaning.procedureSpecifiedForAt
          procedure .resonanceFrequency .selected .selected) ∧
      ¬procedureWithoutMeaning.hasPhysicalMeaningAt
        .resonanceFrequency .selected .selected := by
  exact ⟨⟨.spectroscopicScan, trivial⟩, id⟩

theorem operational_roles_distinguish_systems_regimes_quantities_and_control_procedures :
    observerRelativeAccess.OperationallyAccessible
        .inside .resonanceFrequency .selected .selected ∧
      observerRelativeAccess.OperationallyAccessible
          .inside .backgroundTemperature .control .control ∧
        ¬observerRelativeAccess.OperationallyAccessible
          .inside .resonanceFrequency .control .control ∧
          performedMeasurement.MeasurementPerformedAt
              .inside .backgroundTemperature .control .control ∧
            noMeasurementPerformance.MeasurementPerformedAt
                .inside .backgroundTemperature .control .control ∧
              existingPhysicalQuantity.ObserverIndependentExistence
                  .backgroundTemperature .control .control ∧
                meaningWithoutProcedure.ProcedureGroundedMeaningAt
                  .backgroundTemperature .control .control := by
  simp [OperationalAccessContext.OperationallyAccessible,
    MeasurementPerformanceContext.MeasurementPerformedAt,
    PhysicalExistenceContext.ObserverIndependentExistence,
    OperationalMeaningContext.ProcedureGroundedMeaningAt,
    observerRelativeAccess, performedMeasurement,
    noMeasurementPerformance, existingPhysicalQuantity,
    meaningWithoutProcedure, quantityBelongsToSystemAt,
    procedureMeasuresQuantity, apparatusImplementsProcedure]
  exact ⟨.radiometricScan, trivial⟩

end Countermodels

end PhysicsLogic.Philosophy.Observability
