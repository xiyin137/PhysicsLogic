/-!
# Archived Broad Preparation, Measurement, and Records Context

This former active module bundled preparation, indication, value possession,
state change, record access, and intersubjectivity into one context. It is
retained as executable historical material; the active module now exposes
only the exact relation families used by paper deductions.

This module separates preparation, intervention, a concrete measurement run,
record indication, calibration, disturbance, and access to a record.  The
relations are neutral about whether measurement reveals or creates a value.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.Measurement

universe uSystem uState uPreparation uIntervention uProcedure uApparatus
  uQuantity uValue uRecord uAgent uRegime

structure MeasurementContext
    (System : Type uSystem) (State : Type uState)
    (Preparation : Type uPreparation) (Intervention : Type uIntervention)
    (Procedure : Type uProcedure) (Apparatus : Type uApparatus)
    (Quantity : Type uQuantity) (Value : Type uValue)
    (Record : Type uRecord) (Agent : Type uAgent) (Regime : Type uRegime) where
  prepares : Preparation → System → State → Regime → Prop
  performs :
    Procedure → Apparatus → Intervention → System →
      State → State → Record → Regime → Prop
  quantityHasValue : Quantity → System → State → Value → Prop
  recordIndicates : Record → Quantity → Value → Regime → Prop
  recordAvailableTo : Agent → Record → Regime → Prop
  stateEquivalent : State → State → Regime → Prop

variable
  {System : Type uSystem} {State : Type uState}
  {Preparation : Type uPreparation} {Intervention : Type uIntervention}
  {Procedure : Type uProcedure} {Apparatus : Type uApparatus}
  {Quantity : Type uQuantity} {Value : Type uValue}
  {Record : Type uRecord} {Agent : Type uAgent} {Regime : Type uRegime}

def MeasurementContext.PreparationRepeatableAt
    (context :
      MeasurementContext System State Preparation Intervention Procedure
        Apparatus Quantity Value Record Agent Regime)
    (preparation : Preparation) (system : System) (regime : Regime) : Prop :=
  (∃ state, context.prepares preparation system state regime) ∧
    ∀ left right,
      context.prepares preparation system left regime →
        context.prepares preparation system right regime →
          context.stateEquivalent left right regime

/--
An indicated run is a concrete performance of the selected procedure that
produces a record assigning some value to the selected quantity.  This witness
keeps claims about a measurement property distinct from laws that hold only
because no run or indication exists.
-/
def MeasurementContext.IndicatedRunAt
    (context :
      MeasurementContext System State Preparation Intervention Procedure
        Apparatus Quantity Value Record Agent Regime)
    (procedure : Procedure) (quantity : Quantity)
    (system : System) (regime : Regime) : Prop :=
  ∃ apparatus intervention preState postState record value,
    context.performs procedure apparatus intervention system
        preState postState record regime ∧
      context.recordIndicates record quantity value regime

/--
The universal correctness clause for a faithful procedure.  On its own this
clause may be vacuous when the selected procedure has no indicated runs.
-/
def MeasurementContext.IndicationFaithfulAt
    (context :
      MeasurementContext System State Preparation Intervention Procedure
        Apparatus Quantity Value Record Agent Regime)
    (procedure : Procedure) (quantity : Quantity)
    (system : System) (regime : Regime) : Prop :=
  ∀ apparatus intervention preState postState record value,
    context.performs procedure apparatus intervention system
        preState postState record regime →
      context.recordIndicates record quantity value regime →
        context.quantityHasValue quantity system preState value

/--
A procedure faithfully measures a quantity when an indicated run actually
occurs and every value it indicates was already a value of the quantity in the
corresponding premeasurement state.
-/
def MeasurementContext.FaithfullyMeasuresAt
    (context :
      MeasurementContext System State Preparation Intervention Procedure
        Apparatus Quantity Value Record Agent Regime)
    (procedure : Procedure) (quantity : Quantity)
    (system : System) (regime : Regime) : Prop :=
  context.IndicatedRunAt procedure quantity system regime ∧
    context.IndicationFaithfulAt procedure quantity system regime

/--
Active unfaithfulness is witnessed by an indicated run whose recorded value
was not a value of the selected quantity in the premeasurement state.  It is
stronger than merely negating `FaithfullyMeasuresAt`, which can also fail when
no measurement occurs.
-/
def MeasurementContext.UnfaithfullyMeasuresAt
    (context :
      MeasurementContext System State Preparation Intervention Procedure
        Apparatus Quantity Value Record Agent Regime)
    (procedure : Procedure) (quantity : Quantity)
    (system : System) (regime : Regime) : Prop :=
  ∃ apparatus intervention preState postState record value,
    context.performs procedure apparatus intervention system
        preState postState record regime ∧
      context.recordIndicates record quantity value regime ∧
        ¬context.quantityHasValue quantity system preState value

/--
A concrete calibration run prepares the reference state, performs the selected
procedure, and obtains a record indicating the expected reference value.
-/
def MeasurementContext.ReferenceCalibrationRunAt
    (context :
      MeasurementContext System State Preparation Intervention Procedure
        Apparatus Quantity Value Record Agent Regime)
    (procedure : Procedure) (quantity : Quantity)
    (preparation : Preparation) (expected : Value)
    (system : System) (regime : Regime) : Prop :=
  ∃ apparatus intervention preState postState record,
    context.prepares preparation system preState regime ∧
      context.performs procedure apparatus intervention system
          preState postState record regime ∧
        context.recordIndicates record quantity expected regime

/--
The exact reference-preparation response law.  This low-level relation may be
vacuous if the reference preparation is never measured.
-/
def MeasurementContext.ReferenceIndicationsMatchAt
    (context :
      MeasurementContext System State Preparation Intervention Procedure
        Apparatus Quantity Value Record Agent Regime)
    (procedure : Procedure) (quantity : Quantity)
    (preparation : Preparation) (expected : Value)
    (system : System) (regime : Regime) : Prop :=
  ∀ apparatus intervention preState postState record value,
    context.prepares preparation system preState regime →
      context.performs procedure apparatus intervention system
          preState postState record regime →
        (context.recordIndicates record quantity value regime ↔
          value = expected)

/--
Calibration requires both a prepared run indicating the reference value and
the exact response law for every run from the reference preparation.
-/
def MeasurementContext.CalibratedBy
    (context :
      MeasurementContext System State Preparation Intervention Procedure
        Apparatus Quantity Value Record Agent Regime)
    (procedure : Procedure) (quantity : Quantity)
    (preparation : Preparation) (expected : Value)
    (system : System) (regime : Regime) : Prop :=
  context.ReferenceCalibrationRunAt
      procedure quantity preparation expected system regime ∧
    context.ReferenceIndicationsMatchAt
      procedure quantity preparation expected system regime

def MeasurementContext.DisturbsAt
    (context :
      MeasurementContext System State Preparation Intervention Procedure
        Apparatus Quantity Value Record Agent Regime)
    (procedure : Procedure) (system : System) (regime : Regime) : Prop :=
  ∃ apparatus intervention preState postState record,
    context.performs procedure apparatus intervention system
        preState postState record regime ∧
      ¬context.stateEquivalent preState postState regime

def MeasurementContext.CreatesMeasuredValueAt
    (context :
      MeasurementContext System State Preparation Intervention Procedure
        Apparatus Quantity Value Record Agent Regime)
    (procedure : Procedure) (quantity : Quantity)
    (system : System) (regime : Regime) : Prop :=
  ∃ apparatus intervention preState postState record value,
    context.performs procedure apparatus intervention system
        preState postState record regime ∧
      context.recordIndicates record quantity value regime ∧
      context.quantityHasValue quantity system postState value ∧
      ¬context.quantityHasValue quantity system preState value

def MeasurementContext.IndicatedRunsAgreeAt
    (context :
      MeasurementContext System State Preparation Intervention Procedure
        Apparatus Quantity Value Record Agent Regime)
    (procedure : Procedure) (quantity : Quantity)
    (system : System) (regime : Regime) : Prop :=
  ∀ apparatus₁ apparatus₂ intervention₁ intervention₂
      preState₁ preState₂ postState₁ postState₂ record₁ record₂ value₁ value₂,
    context.performs procedure apparatus₁ intervention₁ system
        preState₁ postState₁ record₁ regime →
      context.performs procedure apparatus₂ intervention₂ system
          preState₂ postState₂ record₂ regime →
        context.recordIndicates record₁ quantity value₁ regime →
          context.recordIndicates record₂ quantity value₂ regime →
            value₁ = value₂

/--
Agreement among records is substantive only when the selected procedure has
an indicated run.  The agreement clause alone is true in an empty experiment.
-/
def MeasurementContext.RecordAgreementAt
    (context :
      MeasurementContext System State Preparation Intervention Procedure
        Apparatus Quantity Value Record Agent Regime)
    (procedure : Procedure) (quantity : Quantity)
    (system : System) (regime : Regime) : Prop :=
  context.IndicatedRunAt procedure quantity system regime ∧
    context.IndicatedRunsAgreeAt procedure quantity system regime

/--
A concrete record from the selected procedure is available to at least one
agent.  This separately prevents both the run and agent domains from being
empty in a substantive availability claim.
-/
def MeasurementContext.AvailableMeasurementRecordAt
    (context :
      MeasurementContext System State Preparation Intervention Procedure
        Apparatus Quantity Value Record Agent Regime)
    (procedure : Procedure) (system : System) (regime : Regime) : Prop :=
  ∃ apparatus intervention preState postState record agent,
    context.performs procedure apparatus intervention system
        preState postState record regime ∧
      context.recordAvailableTo agent record regime

/--
An intersubjective record witness is one performed record available to two
distinct agents.  Availability to a single agent is operational access, but is
not yet intersubjective agreement or publicity.
-/
def MeasurementContext.IntersubjectiveRecordWitnessAt
    (context :
      MeasurementContext System State Preparation Intervention Procedure
        Apparatus Quantity Value Record Agent Regime)
    (procedure : Procedure) (system : System) (regime : Regime) : Prop :=
  ∃ apparatus intervention preState postState record first second,
    context.performs procedure apparatus intervention system
        preState postState record regime ∧
      first ≠ second ∧
        context.recordAvailableTo first record regime ∧
          context.recordAvailableTo second record regime

/--
The universal public-availability clause for every performed record.  It may
be vacuous without a performed run or without agents.
-/
def MeasurementContext.EveryPerformedRecordAvailableAt
    (context :
      MeasurementContext System State Preparation Intervention Procedure
        Apparatus Quantity Value Record Agent Regime)
    (procedure : Procedure) (system : System) (regime : Regime) : Prop :=
  ∀ apparatus intervention preState postState record,
    context.performs procedure apparatus intervention system
        preState postState record regime →
      ∀ agent, context.recordAvailableTo agent record regime

/--
Intersubjective availability requires a concretely available measurement
record shared by distinct agents and public availability of every record
produced by the procedure.
-/
def MeasurementContext.IntersubjectivelyAvailableAt
    (context :
      MeasurementContext System State Preparation Intervention Procedure
        Apparatus Quantity Value Record Agent Regime)
    (procedure : Procedure) (system : System) (regime : Regime) : Prop :=
  context.IntersubjectiveRecordWitnessAt procedure system regime ∧
    context.EveryPerformedRecordAvailableAt procedure system regime

theorem repeatable_preparation_stabilizes_its_equivalence_class
    (context :
      MeasurementContext System State Preparation Intervention Procedure
        Apparatus Quantity Value Record Agent Regime)
    (preparation : Preparation) (system : System) (regime : Regime)
    (repeatable :
      context.PreparationRepeatableAt preparation system regime)
    (left right : State)
    (leftPrepared : context.prepares preparation system left regime)
    (rightPrepared : context.prepares preparation system right regime) :
    context.stateEquivalent left right regime :=
  repeatable.2 left right leftPrepared rightPrepared

theorem faithful_measurement_recovers_premeasurement_value
    (context :
      MeasurementContext System State Preparation Intervention Procedure
        Apparatus Quantity Value Record Agent Regime)
    (procedure : Procedure) (quantity : Quantity)
    (system : System) (regime : Regime)
    (faithful : context.FaithfullyMeasuresAt procedure quantity system regime)
    (apparatus : Apparatus) (intervention : Intervention)
    (preState postState : State) (record : Record) (value : Value)
    (run :
      context.performs procedure apparatus intervention system
        preState postState record regime)
    (indication : context.recordIndicates record quantity value regime) :
    context.quantityHasValue quantity system preState value :=
  faithful.2 apparatus intervention preState postState record value
    run indication

theorem faithful_measurement_contains_indicated_run
    (context :
      MeasurementContext System State Preparation Intervention Procedure
        Apparatus Quantity Value Record Agent Regime)
    (procedure : Procedure) (quantity : Quantity)
    (system : System) (regime : Regime)
    (faithful : context.FaithfullyMeasuresAt procedure quantity system regime) :
    context.IndicatedRunAt procedure quantity system regime :=
  faithful.1

theorem unfaithful_measurement_refutes_faithfulness
    (context :
      MeasurementContext System State Preparation Intervention Procedure
        Apparatus Quantity Value Record Agent Regime)
    (procedure : Procedure) (quantity : Quantity)
    (system : System) (regime : Regime)
    (unfaithful :
      context.UnfaithfullyMeasuresAt procedure quantity system regime) :
    ¬context.FaithfullyMeasuresAt procedure quantity system regime := by
  intro faithful
  rcases unfaithful with
    ⟨apparatus, intervention, preState, postState, record, value,
      performed, indicated, absent⟩
  exact absent
    (faithful.2 apparatus intervention preState postState record value
      performed indicated)

theorem calibration_fixes_reference_indications
    (context :
      MeasurementContext System State Preparation Intervention Procedure
        Apparatus Quantity Value Record Agent Regime)
    (procedure : Procedure) (quantity : Quantity)
    (preparation : Preparation) (expected : Value)
    (system : System) (regime : Regime)
    (calibrated :
      context.CalibratedBy
        procedure quantity preparation expected system regime)
    (apparatus : Apparatus) (intervention : Intervention)
    (preState postState : State) (record : Record) (value : Value)
    (prepared : context.prepares preparation system preState regime)
    (run :
      context.performs procedure apparatus intervention system
        preState postState record regime)
    (indication : context.recordIndicates record quantity value regime) :
    value = expected :=
  (calibrated.2 apparatus intervention preState postState record value
    prepared run).1 indication

theorem calibration_contains_reference_run
    (context :
      MeasurementContext System State Preparation Intervention Procedure
        Apparatus Quantity Value Record Agent Regime)
    (procedure : Procedure) (quantity : Quantity)
    (preparation : Preparation) (expected : Value)
    (system : System) (regime : Regime)
    (calibrated :
      context.CalibratedBy
        procedure quantity preparation expected system regime) :
    context.ReferenceCalibrationRunAt
      procedure quantity preparation expected system regime :=
  calibrated.1

theorem record_agreement_contains_indicated_run
    (context :
      MeasurementContext System State Preparation Intervention Procedure
        Apparatus Quantity Value Record Agent Regime)
    (procedure : Procedure) (quantity : Quantity)
    (system : System) (regime : Regime)
    (agreement : context.RecordAgreementAt procedure quantity system regime) :
    context.IndicatedRunAt procedure quantity system regime :=
  agreement.1

theorem intersubjective_availability_contains_available_record
    (context :
      MeasurementContext System State Preparation Intervention Procedure
        Apparatus Quantity Value Record Agent Regime)
    (procedure : Procedure) (system : System) (regime : Regime)
    (available :
      context.IntersubjectivelyAvailableAt procedure system regime) :
    context.AvailableMeasurementRecordAt procedure system regime := by
  rcases available.1 with
    ⟨apparatus, intervention, preState, postState, record, first, second,
      performed, distinct, firstAvailable, secondAvailable⟩
  exact
    ⟨apparatus, intervention, preState, postState, record, first,
      performed, firstAvailable⟩

theorem intersubjective_availability_contains_distinct_agent_witness
    (context :
      MeasurementContext System State Preparation Intervention Procedure
        Apparatus Quantity Value Record Agent Regime)
    (procedure : Procedure) (system : System) (regime : Regime)
    (available :
      context.IntersubjectivelyAvailableAt procedure system regime) :
    context.IntersubjectiveRecordWitnessAt procedure system regime :=
  available.1

namespace Countermodels

def noMeasurementRuns :
    MeasurementContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  prepares := fun _ _ _ _ => True
  performs := fun _ _ _ _ _ _ _ _ => False
  quantityHasValue := fun _ _ _ _ => False
  recordIndicates := fun _ _ _ _ => False
  recordAvailableTo := fun _ _ _ => False
  stateEquivalent := fun _ _ _ => True

theorem empty_run_has_vacuous_faithfulness_rule_but_no_faithful_measurement :
    noMeasurementRuns.IndicationFaithfulAt () () () () ∧
      ¬noMeasurementRuns.FaithfullyMeasuresAt () () () () := by
  constructor
  · intro apparatus intervention preState postState record value performed
    exact False.elim performed
  · intro faithful
    rcases faithful.1 with
      ⟨apparatus, intervention, preState, postState, record, value,
        performed, indication⟩
    exact performed

theorem absence_of_runs_is_not_active_unfaithfulness :
    ¬noMeasurementRuns.UnfaithfullyMeasuresAt () () () () := by
  intro unfaithful
  rcases unfaithful with
    ⟨apparatus, intervention, preState, postState, record, value,
      performed, indicated, absent⟩
  exact performed

theorem empty_run_has_vacuous_calibration_rule_but_no_calibration :
    noMeasurementRuns.ReferenceIndicationsMatchAt () () () () () () ∧
      ¬noMeasurementRuns.CalibratedBy () () () () () () := by
  constructor
  · intro apparatus intervention preState postState record value prepared
      performed
    exact False.elim performed
  · intro calibrated
    rcases calibrated.1 with
      ⟨apparatus, intervention, preState, postState, record, prepared,
        performed, indication⟩
    exact performed

theorem empty_run_has_vacuous_agreement_rule_but_no_record_agreement :
    noMeasurementRuns.IndicatedRunsAgreeAt () () () () ∧
      ¬noMeasurementRuns.RecordAgreementAt () () () () := by
  constructor
  · intro apparatus₁ apparatus₂ intervention₁ intervention₂
      preState₁ preState₂ postState₁ postState₂ record₁ record₂ value₁ value₂
      performed₁
    exact False.elim performed₁
  · intro agreement
    rcases agreement.1 with
      ⟨apparatus, intervention, preState, postState, record, value,
        performed, indication⟩
    exact performed

theorem empty_run_has_vacuous_availability_rule_but_no_available_record :
    noMeasurementRuns.EveryPerformedRecordAvailableAt () () () ∧
      ¬noMeasurementRuns.AvailableMeasurementRecordAt () () () ∧
        ¬noMeasurementRuns.IntersubjectivelyAvailableAt () () () := by
  constructor
  · intro apparatus intervention preState postState record performed
    exact False.elim performed
  · constructor
    · intro available
      rcases available with
        ⟨apparatus, intervention, preState, postState, record, agent,
          performed, recordAvailable⟩
      exact performed
    · intro available
      rcases available.1 with
        ⟨apparatus, intervention, preState, postState, record, first, second,
          performed, distinct, firstAvailable, secondAvailable⟩
      exact performed

def singleAgentPublicRecord :
    MeasurementContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  prepares := fun _ _ _ _ => True
  performs := fun _ _ _ _ _ _ _ _ => True
  quantityHasValue := fun _ _ _ _ => True
  recordIndicates := fun _ _ _ _ => True
  recordAvailableTo := fun _ _ _ => True
  stateEquivalent := fun _ _ _ => True

theorem one_agent_record_availability_is_not_intersubjectivity :
    singleAgentPublicRecord.AvailableMeasurementRecordAt () () () ∧
      singleAgentPublicRecord.EveryPerformedRecordAvailableAt () () () ∧
        ¬singleAgentPublicRecord.IntersubjectivelyAvailableAt () () () := by
  refine ⟨⟨(), (), (), (), (), (), trivial, trivial⟩, ?_, ?_⟩
  · intro apparatus intervention preState postState record performed agent
    exact trivial
  · intro intersubjective
    rcases intersubjective.1 with
      ⟨apparatus, intervention, preState, postState, record, agent,
        other, performed, distinct, firstAvailable, secondAvailable⟩
    cases agent
    cases other
    exact distinct rfl

inductive TestState where
  | before
  | after
deriving DecidableEq

inductive StableValue where
  | stable
deriving DecidableEq

def disturbingButRevealing :
    MeasurementContext
      Unit TestState Unit Unit Unit Unit Unit StableValue Unit Unit Unit where
  prepares := fun _ _ state _ => state = .before
  performs := fun _ _ _ _ preState postState _ _ =>
    preState = .before ∧ postState = .after
  quantityHasValue := fun _ _ _ value => value = .stable
  recordIndicates := fun _ _ value _ => value = .stable
  recordAvailableTo := fun _ _ _ => True
  stateEquivalent := fun left right _ => left = right

theorem disturbing_measurement_changes_state :
    disturbingButRevealing.DisturbsAt () () () := by
  refine ⟨(), (), .before, .after, (), ?_, ?_⟩
  · exact ⟨rfl, rfl⟩
  · intro equality
    cases equality

theorem disturbing_measurement_does_not_create_measured_value :
    ¬disturbingButRevealing.CreatesMeasuredValueAt () () () () := by
  intro creates
  obtain ⟨apparatus, intervention, preState, postState, record, value,
    run, indication, postValue, absentBefore⟩ := creates
  exact absentBefore indication

theorem disturbance_does_not_imply_creation_of_the_measured_value :
    disturbingButRevealing.DisturbsAt () () () ∧
      ¬disturbingButRevealing.CreatesMeasuredValueAt () () () () :=
  ⟨disturbing_measurement_changes_state,
    disturbing_measurement_does_not_create_measured_value⟩

inductive BiasedValue where
  | actual
  | reported
deriving DecidableEq

def agreeingButBiased :
    MeasurementContext
      Unit Unit Unit Unit Unit Unit Unit BiasedValue Unit Unit Unit where
  prepares := fun _ _ _ _ => True
  performs := fun _ _ _ _ _ _ _ _ => True
  quantityHasValue := fun _ _ _ value => value = .actual
  recordIndicates := fun _ _ value _ => value = .reported
  recordAvailableTo := fun _ _ _ => True
  stateEquivalent := fun _ _ _ => True

theorem biased_records_agree :
    agreeingButBiased.RecordAgreementAt () () () () := by
  constructor
  · exact ⟨(), (), (), (), (), .reported, trivial, rfl⟩
  · intro apparatus₁ apparatus₂ intervention₁ intervention₂
      preState₁ preState₂ postState₁ postState₂ record₁ record₂ value₁ value₂
      run₁ run₂ indication₁ indication₂
    exact indication₁.trans indication₂.symm

theorem agreeing_biased_procedure_is_not_faithful :
    ¬agreeingButBiased.FaithfullyMeasuresAt () () () () := by
  exact unfaithful_measurement_refutes_faithfulness
    agreeingButBiased () () () ()
      ⟨(), (), (), (), (), .reported, trivial, rfl, fun equality => by
        cases equality⟩

theorem agreeing_biased_procedure_is_actively_unfaithful :
    agreeingButBiased.UnfaithfullyMeasuresAt () () () () :=
  ⟨(), (), (), (), (), .reported, trivial, rfl, fun equality => by
    cases equality⟩

theorem record_agreement_does_not_imply_measurement_accuracy :
    agreeingButBiased.RecordAgreementAt () () () () ∧
      agreeingButBiased.UnfaithfullyMeasuresAt () () () () :=
  ⟨biased_records_agree, agreeing_biased_procedure_is_actively_unfaithful⟩

end Countermodels

end PhysicsLogic.Philosophy.Measurement
