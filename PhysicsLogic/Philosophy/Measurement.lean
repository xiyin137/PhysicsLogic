/-!
# Exact Measurement Semantics

The active measurement layer separates value indication, reference calibration,
state change, and record-conditioned inference into proof-free contracts
supported by paper deductions. These have different physical content and do not share a catch-all
context. In particular, a paper concerned only with disturbance need not
invent preparation, value-possession, or record-access relations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.Measurement

universe uSystem uState uPreparation uIntervention uProcedure uApparatus
  uQuantity uValue uRecord uRegime

/--
Relations needed to ask whether an indicated value reveals a value possessed
by the system before the selected measurement run.
-/
structure ValueIndicationContext
    (System : Type uSystem) (State : Type uState)
    (Intervention : Type uIntervention) (Procedure : Type uProcedure)
    (Apparatus : Type uApparatus) (Quantity : Type uQuantity)
    (Value : Type uValue) (Record : Type uRecord) (Regime : Type uRegime) where
  performs :
    Procedure -> Apparatus -> Intervention -> System ->
      State -> State -> Record -> Regime -> Prop
  quantityHasValue : Quantity -> System -> State -> Value -> Prop
  recordIndicates : Record -> Quantity -> Value -> Regime -> Prop

/--
Relations needed for a prepared reference run and its response law. Calibration
does not require a separate claim that the calibrated quantity was already
possessed by the reference system.
-/
structure ReferenceCalibrationContext
    (System : Type uSystem) (State : Type uState)
    (Preparation : Type uPreparation) (Intervention : Type uIntervention)
    (Procedure : Type uProcedure) (Apparatus : Type uApparatus)
    (Quantity : Type uQuantity) (Value : Type uValue)
    (Record : Type uRecord) (Regime : Type uRegime) where
  prepares : Preparation -> System -> State -> Regime -> Prop
  performs :
    Procedure -> Apparatus -> Intervention -> System ->
      State -> State -> Record -> Regime -> Prop
  recordIndicates : Record -> Quantity -> Value -> Regime -> Prop

/--
Relations needed to say that a performed measurement changes the system state.
No indication, calibration, or value-creation semantics are implied.
-/
structure StateChangeMeasurementContext
    (System : Type uSystem) (State : Type uState)
    (Intervention : Type uIntervention) (Procedure : Type uProcedure)
    (Apparatus : Type uApparatus) (Record : Type uRecord)
    (Regime : Type uRegime) where
  performs :
    Procedure -> Apparatus -> Intervention -> System ->
      State -> State -> Record -> Regime -> Prop
  stateEquivalent : State -> State -> Regime -> Prop

variable
  {System : Type uSystem} {State : Type uState}
  {Preparation : Type uPreparation} {Intervention : Type uIntervention}
  {Procedure : Type uProcedure} {Apparatus : Type uApparatus}
  {Quantity : Type uQuantity} {Value : Type uValue}
  {Record : Type uRecord} {Regime : Type uRegime}

namespace CountermodelData

inductive TestSystem where
  | selectedSystem
  | controlSystem
deriving DecidableEq

inductive TestState where
  | prepared
  | disturbed
  | control
deriving DecidableEq

inductive TestPreparation where
  | referencePreparation
  | controlPreparation
deriving DecidableEq

inductive TestIntervention where
  | probe
  | idle
deriving DecidableEq

inductive TestProcedure where
  | selectedProcedure
  | controlProcedure
deriving DecidableEq

inductive TestApparatus where
  | calibratedDetector
  | controlDetector
deriving DecidableEq

inductive TestQuantity where
  | selectedQuantity
  | controlQuantity
deriving DecidableEq

inductive TestValue where
  | actual
  | reported
deriving DecidableEq

inductive TestRecord where
  | selectedRecord
  | controlRecord
deriving DecidableEq

inductive TestRegime where
  | declared
  | excluded
deriving DecidableEq

end CountermodelData

namespace ValueIndicationContext

variable
  (context : ValueIndicationContext
    System State Intervention Procedure Apparatus Quantity Value Record Regime)

/-- A concrete performed run whose record assigns a value to the quantity. -/
def IndicatedRunAt
    (procedure : Procedure) (quantity : Quantity)
    (system : System) (regime : Regime) : Prop :=
  exists apparatus intervention preState postState record value,
    context.performs procedure apparatus intervention system
        preState postState record regime /\
      context.recordIndicates record quantity value regime

/--
The universal correctness law. It may hold vacuously when no indicated run
occurs, so it is not itself a substantive faithful-measurement claim.
-/
def IndicationFaithfulAt
    (procedure : Procedure) (quantity : Quantity)
    (system : System) (regime : Regime) : Prop :=
  forall apparatus intervention preState postState record value,
    context.performs procedure apparatus intervention system
        preState postState record regime ->
      context.recordIndicates record quantity value regime ->
        context.quantityHasValue quantity system preState value

/-- A faithful procedure has an indicated run and satisfies the correctness law. -/
def FaithfullyMeasuresAt
    (procedure : Procedure) (quantity : Quantity)
    (system : System) (regime : Regime) : Prop :=
  context.IndicatedRunAt procedure quantity system regime /\
    context.IndicationFaithfulAt procedure quantity system regime

/--
Active unfaithfulness is witnessed by a recorded value absent from the
premeasurement state, rather than by the mere absence of a faithful run.
-/
def UnfaithfullyMeasuresAt
    (procedure : Procedure) (quantity : Quantity)
    (system : System) (regime : Regime) : Prop :=
  exists apparatus intervention preState postState record value,
    context.performs procedure apparatus intervention system
        preState postState record regime /\
      context.recordIndicates record quantity value regime /\
        Not (context.quantityHasValue quantity system preState value)

theorem faithful_measurement_recovers_premeasurement_value
    (procedure : Procedure) (quantity : Quantity)
    (system : System) (regime : Regime)
    (faithful : context.FaithfullyMeasuresAt procedure quantity system regime)
    (apparatus : Apparatus) (intervention : Intervention)
    (preState postState : State) (record : Record) (value : Value)
    (run : context.performs procedure apparatus intervention system
      preState postState record regime)
    (indication : context.recordIndicates record quantity value regime) :
    context.quantityHasValue quantity system preState value :=
  faithful.2 apparatus intervention preState postState record value
    run indication

theorem faithful_measurement_contains_indicated_run
    (procedure : Procedure) (quantity : Quantity)
    (system : System) (regime : Regime)
    (faithful : context.FaithfullyMeasuresAt procedure quantity system regime) :
    context.IndicatedRunAt procedure quantity system regime :=
  faithful.1

theorem unfaithful_measurement_refutes_faithfulness
    (procedure : Procedure) (quantity : Quantity)
    (system : System) (regime : Regime)
    (unfaithful :
      context.UnfaithfullyMeasuresAt procedure quantity system regime) :
    Not (context.FaithfullyMeasuresAt procedure quantity system regime) := by
  intro faithful
  rcases unfaithful with
    ⟨apparatus, intervention, preState, postState, record, value,
      performed, indicated, absent⟩
  exact absent
    (faithful.2 apparatus intervention preState postState record value
      performed indicated)

namespace Countermodels

open CountermodelData

def noIndicatedRuns :
    ValueIndicationContext
      TestSystem TestState TestIntervention TestProcedure TestApparatus
        TestQuantity TestValue TestRecord TestRegime where
  performs := fun procedure apparatus intervention system
      preState postState record regime =>
    procedure = .controlProcedure /\ apparatus = .controlDetector /\
      intervention = .idle /\ system = .controlSystem /\
        preState = .control /\ postState = .control /\
          record = .controlRecord /\ regime = .declared
  quantityHasValue := fun quantity system state value =>
    quantity = .selectedQuantity /\ system = .selectedSystem /\
      state = .prepared /\ value = .actual
  recordIndicates := fun record quantity value regime =>
    record = .controlRecord /\ quantity = .controlQuantity /\
      value = .actual /\ regime = .declared

theorem control_run_exists_without_selected_value_indication :
    noIndicatedRuns.performs
        .controlProcedure .controlDetector .idle .controlSystem
          .control .control .controlRecord .declared /\
      noIndicatedRuns.recordIndicates
          .controlRecord .controlQuantity .actual .declared /\
        Not (noIndicatedRuns.IndicatedRunAt
          .selectedProcedure .selectedQuantity .selectedSystem .declared) := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  rintro ⟨apparatus, intervention, preState, postState, record, value,
    performed, _indication⟩
  exact TestProcedure.noConfusion performed.1

theorem empty_run_has_vacuous_faithfulness_rule_but_no_faithful_measurement :
    noIndicatedRuns.IndicationFaithfulAt
        .selectedProcedure .selectedQuantity .selectedSystem .declared /\
      Not (noIndicatedRuns.FaithfullyMeasuresAt
        .selectedProcedure .selectedQuantity .selectedSystem .declared) := by
  constructor
  · intro apparatus intervention preState postState record value performed
    exact TestProcedure.noConfusion performed.1
  · intro faithful
    rcases faithful.1 with
      ⟨apparatus, intervention, preState, postState, record, value,
        performed, indication⟩
    exact TestProcedure.noConfusion performed.1

theorem absence_of_runs_is_not_active_unfaithfulness :
    Not (noIndicatedRuns.UnfaithfullyMeasuresAt
      .selectedProcedure .selectedQuantity .selectedSystem .declared) := by
  intro unfaithful
  rcases unfaithful with
    ⟨apparatus, intervention, preState, postState, record, value,
      performed, indicated, absent⟩
  exact TestProcedure.noConfusion performed.1

def biasedIndication :
    ValueIndicationContext
      TestSystem TestState TestIntervention TestProcedure TestApparatus
        TestQuantity TestValue TestRecord TestRegime where
  performs := fun procedure apparatus intervention system
      preState postState record regime =>
    procedure = .selectedProcedure /\ apparatus = .calibratedDetector /\
      intervention = .probe /\ system = .selectedSystem /\
        preState = .prepared /\ postState = .disturbed /\
          record = .selectedRecord /\ regime = .declared
  quantityHasValue := fun quantity system state value =>
    quantity = .selectedQuantity /\ system = .selectedSystem /\
      state = .prepared /\ value = .actual
  recordIndicates := fun record quantity value regime =>
    record = .selectedRecord /\ quantity = .selectedQuantity /\
      value = .reported /\ regime = .declared

theorem biased_record_distinguishes_actual_and_indicated_values :
    biasedIndication.quantityHasValue
        .selectedQuantity .selectedSystem .prepared .actual /\
      Not (biasedIndication.quantityHasValue
        .selectedQuantity .selectedSystem .prepared .reported) /\
        biasedIndication.recordIndicates
            .selectedRecord .selectedQuantity .reported .declared /\
          Not (biasedIndication.recordIndicates
            .selectedRecord .selectedQuantity .actual .declared) := by
  simp [biasedIndication]

theorem indicated_run_can_be_actively_unfaithful :
    biasedIndication.IndicatedRunAt
        .selectedProcedure .selectedQuantity .selectedSystem .declared /\
      biasedIndication.UnfaithfullyMeasuresAt
        .selectedProcedure .selectedQuantity .selectedSystem .declared := by
  constructor
  · exact
      ⟨.calibratedDetector, .probe, .prepared, .disturbed,
        .selectedRecord, .reported,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        ⟨rfl, rfl, rfl, rfl⟩⟩
  · exact
      ⟨.calibratedDetector, .probe, .prepared, .disturbed,
        .selectedRecord, .reported,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        ⟨rfl, rfl, rfl, rfl⟩,
        fun actual => TestValue.noConfusion actual.2.2.2⟩

end Countermodels
end ValueIndicationContext

namespace ReferenceCalibrationContext

variable
  (context : ReferenceCalibrationContext
    System State Preparation Intervention Procedure Apparatus Quantity Value
      Record Regime)

/-- A prepared reference state is actually measured and yields the expected value. -/
def ReferenceCalibrationRunAt
    (procedure : Procedure) (quantity : Quantity)
    (preparation : Preparation) (expected : Value)
    (system : System) (regime : Regime) : Prop :=
  exists apparatus intervention preState postState record,
    context.prepares preparation system preState regime /\
      context.performs procedure apparatus intervention system
          preState postState record regime /\
        context.recordIndicates record quantity expected regime

/-- The exact response law for every measured state from the reference preparation. -/
def ReferenceIndicationsMatchAt
    (procedure : Procedure) (quantity : Quantity)
    (preparation : Preparation) (expected : Value)
    (system : System) (regime : Regime) : Prop :=
  forall apparatus intervention preState postState record value,
    context.prepares preparation system preState regime ->
      context.performs procedure apparatus intervention system
          preState postState record regime ->
        (context.recordIndicates record quantity value regime <->
          value = expected)

/-- Calibration combines a concrete reference run with its response law. -/
def CalibratedBy
    (procedure : Procedure) (quantity : Quantity)
    (preparation : Preparation) (expected : Value)
    (system : System) (regime : Regime) : Prop :=
  context.ReferenceCalibrationRunAt
      procedure quantity preparation expected system regime /\
    context.ReferenceIndicationsMatchAt
      procedure quantity preparation expected system regime

theorem calibration_fixes_reference_indications
    (procedure : Procedure) (quantity : Quantity)
    (preparation : Preparation) (expected : Value)
    (system : System) (regime : Regime)
    (calibrated : context.CalibratedBy
      procedure quantity preparation expected system regime)
    (apparatus : Apparatus) (intervention : Intervention)
    (preState postState : State) (record : Record) (value : Value)
    (prepared : context.prepares preparation system preState regime)
    (run : context.performs procedure apparatus intervention system
      preState postState record regime)
    (indication : context.recordIndicates record quantity value regime) :
    value = expected :=
  (calibrated.2 apparatus intervention preState postState record value
    prepared run).1 indication

theorem calibration_contains_reference_run
    (procedure : Procedure) (quantity : Quantity)
    (preparation : Preparation) (expected : Value)
    (system : System) (regime : Regime)
    (calibrated : context.CalibratedBy
      procedure quantity preparation expected system regime) :
    context.ReferenceCalibrationRunAt
      procedure quantity preparation expected system regime :=
  calibrated.1

namespace Countermodels

open CountermodelData

def noReferenceRuns :
    ReferenceCalibrationContext
      TestSystem TestState TestPreparation TestIntervention
        TestProcedure TestApparatus TestQuantity TestValue
          TestRecord TestRegime where
  prepares := fun preparation system state regime =>
    (preparation = .referencePreparation /\
      system = .selectedSystem /\ state = .prepared /\
        regime = .declared) \/
      (preparation = .controlPreparation /\
        system = .controlSystem /\ state = .control /\
          regime = .declared)
  performs := fun procedure apparatus intervention system
      preState postState record regime =>
    procedure = .controlProcedure /\ apparatus = .controlDetector /\
      intervention = .idle /\ system = .controlSystem /\
        preState = .control /\ postState = .control /\
          record = .controlRecord /\ regime = .declared
  recordIndicates := fun record quantity value regime =>
    record = .controlRecord /\ quantity = .controlQuantity /\
      value = .actual /\ regime = .declared

theorem prepared_reference_and_control_run_do_not_create_selected_calibration :
    noReferenceRuns.prepares
        .referencePreparation .selectedSystem .prepared .declared /\
      noReferenceRuns.performs
          .controlProcedure .controlDetector .idle .controlSystem
            .control .control .controlRecord .declared /\
        Not (noReferenceRuns.CalibratedBy
          .selectedProcedure .selectedQuantity
            .referencePreparation .actual .selectedSystem .declared) := by
  refine ⟨Or.inl ⟨rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  intro calibrated
  rcases calibrated.1 with
    ⟨apparatus, intervention, preState, postState, record, _prepared,
      performed, _indication⟩
  exact TestProcedure.noConfusion performed.1

theorem empty_run_has_vacuous_response_law_but_no_calibration :
    noReferenceRuns.ReferenceIndicationsMatchAt
        .selectedProcedure .selectedQuantity
          .referencePreparation .actual .selectedSystem .declared /\
      Not (noReferenceRuns.CalibratedBy
        .selectedProcedure .selectedQuantity
          .referencePreparation .actual .selectedSystem .declared) := by
  constructor
  · intro apparatus intervention preState postState record value prepared
      performed
    exact TestProcedure.noConfusion performed.1
  · intro calibrated
    rcases calibrated.1 with
      ⟨apparatus, intervention, preState, postState, record, prepared,
        performed, indication⟩
    exact TestProcedure.noConfusion performed.1

end Countermodels
end ReferenceCalibrationContext

namespace StateChangeMeasurementContext

variable
  (context : StateChangeMeasurementContext
    System State Intervention Procedure Apparatus Record Regime)

/-- A concrete performed measurement whose post-state is inequivalent to its pre-state. -/
def DisturbsAt
    (procedure : Procedure) (system : System) (regime : Regime) : Prop :=
  exists apparatus intervention preState postState record,
    context.performs procedure apparatus intervention system
        preState postState record regime /\
      Not (context.stateEquivalent preState postState regime)

namespace Countermodels

open CountermodelData

def changingRun :
    StateChangeMeasurementContext
      TestSystem TestState TestIntervention TestProcedure
        TestApparatus TestRecord TestRegime where
  performs := fun procedure apparatus intervention system
      preState postState record regime =>
    procedure = .selectedProcedure /\ apparatus = .calibratedDetector /\
      intervention = .probe /\ system = .selectedSystem /\
        preState = .prepared /\ postState = .disturbed /\
          record = .selectedRecord /\ regime = .declared
  stateEquivalent := fun left right regime =>
    left = right /\ regime = .declared

theorem disturbance_distinguishes_intervention_states_and_detector_record :
    changingRun.performs
        .selectedProcedure .calibratedDetector .probe .selectedSystem
          .prepared .disturbed .selectedRecord .declared /\
      Not (changingRun.performs
        .selectedProcedure .calibratedDetector .idle .selectedSystem
          .prepared .disturbed .selectedRecord .declared) /\
        Not (changingRun.stateEquivalent
          .prepared .disturbed .declared) := by
  simp [changingRun]

theorem performed_inequivalent_state_change_is_disturbance :
    changingRun.DisturbsAt
      .selectedProcedure .selectedSystem .declared := by
  refine
    ⟨.calibratedDetector, .probe, .prepared, .disturbed,
      .selectedRecord, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  intro equality
  exact TestState.noConfusion equality.1

end Countermodels
end StateChangeMeasurementContext

universe uConfiguration uRecordObserver uReadout uRecordedValue

/--
Record access within one specified physical description. Configurations may
be classical runs or supported quantum alternatives; the context does not
declare them observer-independent worlds or supply a probability law.
-/
structure RecordAccessContext (Configuration : Type uConfiguration)
    (Observer : Type uRecordObserver) (Readout : Type uReadout)
    (Value : Type uRecordedValue) where
  admissible : Configuration -> Prop
  recordAt : Observer -> Configuration -> Readout
  valueAt : Configuration -> Value

namespace RecordAccessContext

variable {Configuration : Type uConfiguration} {Observer : Type uRecordObserver}
  {Readout : Type uReadout} {Value : Type uRecordedValue}

universe uEncodedReadout
variable {EncodedReadout : Type uEncodedReadout}

/-- Deterministic processing of the recorded data, not a change of the
admitted physical configurations, their values, or the measurement dynamics. -/
def mapRecords (context : RecordAccessContext Configuration Observer Readout Value)
    (encode : Readout → EncodedReadout) :
    RecordAccessContext Configuration Observer EncodedReadout Value where
  admissible := context.admissible
  recordAt := fun observer configuration => encode (context.recordAt observer configuration)
  valueAt := context.valueAt

def RecordFiberAt (context : RecordAccessContext Configuration Observer Readout Value)
    (observer : Observer) (record : Readout) (configuration : Configuration) : Prop :=
  context.admissible configuration ∧ context.recordAt observer configuration = record

/--
A realized record constrains a physical value when every compatible
configuration satisfies the specified property. This need not identify an
exact value, assign a probability, or identify the actual configuration.
-/
def RecordConstrainsValueAt
    (context : RecordAccessContext Configuration Observer Readout Value)
    (observer : Observer) (record : Readout) (property : Value -> Prop) : Prop :=
  (∃ configuration, context.RecordFiberAt observer record configuration) ∧
    ∀ configuration, context.RecordFiberAt observer record configuration ->
      property (context.valueAt configuration)

/-- A realized record determines a value only if every compatible alternative agrees. -/
def RecordDeterminesValueAt
    (context : RecordAccessContext Configuration Observer Readout Value)
    (observer : Observer) (record : Readout) (value : Value) : Prop :=
  context.RecordConstrainsValueAt observer record (fun candidate => candidate = value)

def NonvacuousRecordAgreementAt
    (context : RecordAccessContext Configuration Observer Readout Value)
    (first second : Observer) : Prop :=
  first ≠ second ∧ (∃ configuration, context.admissible configuration) ∧
    ∀ configuration, context.admissible configuration ->
      context.recordAt first configuration = context.recordAt second configuration

/-- Refinement compares accessible records on the same admissible configurations. -/
def RecordsRefineAt (context : RecordAccessContext Configuration Observer Readout Value)
    (fine coarse : Observer) : Prop :=
  ∀ first second, context.admissible first -> context.admissible second ->
    context.recordAt fine first = context.recordAt fine second ->
      context.recordAt coarse first = context.recordAt coarse second

theorem determined_record_value_is_unique
    (context : RecordAccessContext Configuration Observer Readout Value)
    (observer : Observer) (record : Readout) (first second : Value)
    (left : context.RecordDeterminesValueAt observer record first)
    (right : context.RecordDeterminesValueAt observer record second) : first = second := by
  obtain ⟨configuration, realized⟩ := left.1
  exact (left.2 configuration realized).symm.trans (right.2 configuration realized)

theorem calibrated_decoder_determines_record_value
    (context : RecordAccessContext Configuration Observer Readout Value)
    (observer : Observer) (decode : Readout -> Value)
    (calibrated : ∀ configuration, context.admissible configuration ->
      decode (context.recordAt observer configuration) = context.valueAt configuration)
    (actual : Configuration) (realized : context.admissible actual) :
    context.RecordDeterminesValueAt observer (context.recordAt observer actual)
      (context.valueAt actual) := by
  refine ⟨⟨actual, realized, rfl⟩, ?_⟩
  intro alternative compatible
  rw [← calibrated alternative compatible.1, compatible.2, calibrated actual realized]

theorem ambiguous_record_does_not_determine_a_value
    (context : RecordAccessContext Configuration Observer Readout Value)
    (observer : Observer) (first second : Configuration)
    (firstRealized : context.admissible first)
    (secondRealized : context.admissible second)
    (sameRecord : context.recordAt observer first = context.recordAt observer second)
    (differentValues : context.valueAt first ≠ context.valueAt second) :
    ¬∃ value, context.RecordDeterminesValueAt observer (context.recordAt observer first) value := by
  rintro ⟨value, determines⟩
  exact differentValues ((determines.2 first ⟨firstRealized, rfl⟩).trans
    (determines.2 second ⟨secondRealized, sameRecord.symm⟩).symm)

theorem finer_records_preserve_determined_values
    (context : RecordAccessContext Configuration Observer Readout Value)
    (fine coarse : Observer) (refines : context.RecordsRefineAt fine coarse)
    (actual : Configuration) (realized : context.admissible actual) (value : Value)
    (determines : context.RecordDeterminesValueAt coarse
      (context.recordAt coarse actual) value) :
    context.RecordDeterminesValueAt fine (context.recordAt fine actual) value := by
  refine ⟨⟨actual, realized, rfl⟩, ?_⟩
  intro alternative compatible
  exact determines.2 alternative ⟨compatible.1,
    refines alternative actual compatible.1 realized compatible.2⟩

theorem agreeing_records_transfer_determined_values
    (context : RecordAccessContext Configuration Observer Readout Value)
    (first second : Observer) (agreement : context.NonvacuousRecordAgreementAt first second)
    (record : Readout) (value : Value)
    (determines : context.RecordDeterminesValueAt first record value) :
    context.RecordDeterminesValueAt second record value := by
  obtain ⟨actual, realized, reading⟩ := determines.1
  refine ⟨⟨actual, realized, (agreement.2.2 actual realized).symm.trans reading⟩, ?_⟩
  intro alternative compatible
  exact determines.2 alternative ⟨compatible.1,
    (agreement.2.2 alternative compatible.1).trans compatible.2⟩

theorem record_determination_iff_equality_constraint
    (context : RecordAccessContext Configuration Observer Readout Value)
    (observer : Observer) (record : Readout) (value : Value) :
    context.RecordDeterminesValueAt observer record value ↔
      context.RecordConstrainsValueAt observer record (fun candidate => candidate = value) :=
  Iff.rfl

theorem record_constraint_holds_on_compatible_configuration
    (context : RecordAccessContext Configuration Observer Readout Value)
    (observer : Observer) (record : Readout) (property : Value -> Prop)
    (constrained : context.RecordConstrainsValueAt observer record property)
    (configuration : Configuration)
    (compatible : context.RecordFiberAt observer record configuration) :
    property (context.valueAt configuration) :=
  constrained.2 configuration compatible

theorem record_constraint_mono
    (context : RecordAccessContext Configuration Observer Readout Value)
    (observer : Observer) (record : Readout) (first second : Value -> Prop)
    (constrained : context.RecordConstrainsValueAt observer record first)
    (implies : ∀ value, first value -> second value) :
    context.RecordConstrainsValueAt observer record second :=
  ⟨constrained.1, fun configuration compatible =>
    implies _ (constrained.2 configuration compatible)⟩

theorem record_constraints_combine
    (context : RecordAccessContext Configuration Observer Readout Value)
    (observer : Observer) (record : Readout) (first second : Value -> Prop)
    (left : context.RecordConstrainsValueAt observer record first)
    (right : context.RecordConstrainsValueAt observer record second) :
    context.RecordConstrainsValueAt observer record
      (fun value => first value ∧ second value) :=
  ⟨left.1, fun configuration compatible =>
    ⟨left.2 configuration compatible, right.2 configuration compatible⟩⟩

theorem finer_records_preserve_value_constraints
    (context : RecordAccessContext Configuration Observer Readout Value)
    (fine coarse : Observer) (refines : context.RecordsRefineAt fine coarse)
    (actual : Configuration) (realized : context.admissible actual)
    (property : Value -> Prop)
    (constrained : context.RecordConstrainsValueAt coarse
      (context.recordAt coarse actual) property) :
    context.RecordConstrainsValueAt fine (context.recordAt fine actual) property := by
  refine ⟨⟨actual, realized, rfl⟩, ?_⟩
  intro alternative compatible
  exact constrained.2 alternative ⟨compatible.1,
    refines alternative actual compatible.1 realized compatible.2⟩

theorem determined_record_constrains_every_property_of_its_value
    (context : RecordAccessContext Configuration Observer Readout Value)
    (observer : Observer) (record : Readout) (value : Value)
    (determined : context.RecordDeterminesValueAt observer record value)
    (property : Value -> Prop) (holds : property value) :
    context.RecordConstrainsValueAt observer record property := by
  apply context.record_constraint_mono observer record (fun candidate => candidate = value)
    property ((context.record_determination_iff_equality_constraint observer record value).mp determined)
  intro candidate equal
  simpa [equal] using holds

/-- Refinement includes every alternative compatible with the finer record
in the corresponding coarser record fiber. The actual configuration must be
admissible; merely matching a displayed number does not supply that premise. -/
theorem records_refine_iff_fiber_inclusion
    (context : RecordAccessContext Configuration Observer Readout Value)
    (fine coarse : Observer) :
    context.RecordsRefineAt fine coarse ↔
      ∀ actual, context.admissible actual → ∀ alternative,
        context.RecordFiberAt fine (context.recordAt fine actual) alternative →
        context.RecordFiberAt coarse (context.recordAt coarse actual) alternative := by
  constructor
  · intro refines actual admitted alternative compatible
    exact ⟨compatible.1, refines alternative actual compatible.1 admitted compatible.2⟩
  · intro included first second firstAdmitted secondAdmitted same
    exact (included second secondAdmitted first ⟨firstAdmitted, same⟩).2

/-- On the admitted domain, a coarse record is recoverable from a finer one.
The decoder need not be computable or physically implemented. Its values on
unrealized records are unconstrained, and refinement alone need not be strict
or nonvacuous. No property of the selected physical value is used. -/
theorem records_refine_iff_coarse_record_decoder
    (context : RecordAccessContext Configuration Observer Readout Value)
    (fine coarse : Observer) :
    context.RecordsRefineAt fine coarse ↔
      ∃ decode : Readout → Readout, ∀ configuration, context.admissible configuration →
        decode (context.recordAt fine configuration) = context.recordAt coarse configuration := by
  classical
  constructor
  · intro refines
    let decode (record : Readout) : Readout :=
      if realized : ∃ configuration, context.RecordFiberAt fine record configuration then
        context.recordAt coarse (Classical.choose realized)
      else record
    refine ⟨decode, ?_⟩
    intro configuration admitted
    have realized : ∃ alternative,
        context.RecordFiberAt fine (context.recordAt fine configuration) alternative :=
      ⟨configuration, admitted, rfl⟩
    dsimp only [decode]
    rw [dif_pos realized]
    have compatible := Classical.choose_spec realized
    exact refines _ configuration compatible.1 admitted compatible.2
  · rintro ⟨decode, recovers⟩ first second firstAdmitted secondAdmitted same
    rw [← recovers first firstAdmitted, ← recovers second secondAdmitted, same]

/-- Processing can merge record fibers, but cannot add information to an
actually realized original record. Realizability cannot be inferred backwards
from the existence of some record with the same processed readout. -/
theorem record_processing_cannot_strengthen_realized_constraints
    (context : RecordAccessContext Configuration Observer Readout Value)
    (encode : Readout → EncodedReadout) (observer : Observer)
    (actual : Configuration) (admitted : context.admissible actual)
    (property : Value → Prop)
    (processed : (context.mapRecords encode).RecordConstrainsValueAt observer
      (encode (context.recordAt observer actual)) property) :
    context.RecordConstrainsValueAt observer (context.recordAt observer actual) property := by
  refine ⟨⟨actual, admitted, rfl⟩, ?_⟩
  intro alternative compatible
  exact processed.2 alternative ⟨compatible.1, congrArg encode compatible.2⟩

/-- Only the selected record fiber must be reflected on the admitted domain;
global injectivity, surjectivity, and an implemented decoder are unnecessary. -/
theorem mapped_record_fiber_iff_of_reflection
    (context : RecordAccessContext Configuration Observer Readout Value)
    (encode : Readout → EncodedReadout) (observer : Observer) (record : Readout)
    (reflects : ∀ configuration, context.admissible configuration →
      encode (context.recordAt observer configuration) = encode record →
        context.recordAt observer configuration = record)
    (configuration : Configuration) :
    (context.mapRecords encode).RecordFiberAt observer (encode record) configuration ↔
      context.RecordFiberAt observer record configuration := by
  constructor
  · intro compatible
    exact ⟨compatible.1, reflects configuration compatible.1 compatible.2⟩
  · intro compatible
    exact ⟨compatible.1, congrArg encode compatible.2⟩

theorem record_constraints_iff_of_record_fiber_reflection
    (context : RecordAccessContext Configuration Observer Readout Value)
    (encode : Readout → EncodedReadout) (observer : Observer) (record : Readout)
    (reflects : ∀ configuration, context.admissible configuration →
      encode (context.recordAt observer configuration) = encode record →
        context.recordAt observer configuration = record)
    (property : Value → Prop) :
    (context.mapRecords encode).RecordConstrainsValueAt observer (encode record) property ↔
      context.RecordConstrainsValueAt observer record property := by
  have fibers := context.mapped_record_fiber_iff_of_reflection encode observer record reflects
  constructor
  · rintro ⟨⟨actual, compatible⟩, constrained⟩
    exact ⟨⟨actual, (fibers actual).mp compatible⟩,
      fun alternative admitted => constrained alternative ((fibers alternative).mpr admitted)⟩
  · rintro ⟨⟨actual, compatible⟩, constrained⟩
    exact ⟨⟨actual, (fibers actual).mpr compatible⟩,
      fun alternative admitted => constrained alternative ((fibers alternative).mp admitted)⟩

theorem injective_record_processing_preserves_constraints
    (context : RecordAccessContext Configuration Observer Readout Value)
    (encode : Readout → EncodedReadout) (injective : Function.Injective encode)
    (observer : Observer) (record : Readout) (property : Value → Prop) :
    (context.mapRecords encode).RecordConstrainsValueAt observer (encode record) property ↔
      context.RecordConstrainsValueAt observer record property :=
  context.record_constraints_iff_of_record_fiber_reflection encode observer record
    (fun _ _ equal => injective equal) property

/-- Preserving every constraint on the selected value requires the same
possible values, not the same configurations or the same complete records.
This says nothing about probability weights or a statistical sufficient
statistic. The original record is explicitly realized. -/
theorem record_processing_preserves_all_value_constraints_iff
    (context : RecordAccessContext Configuration Observer Readout Value)
    (encode : Readout → EncodedReadout) (observer : Observer)
    (actual : Configuration) (admitted : context.admissible actual) :
    (∀ property : Value → Prop,
      (context.mapRecords encode).RecordConstrainsValueAt observer
          (encode (context.recordAt observer actual)) property ↔
        context.RecordConstrainsValueAt observer (context.recordAt observer actual) property) ↔
      ∀ alternative,
        (context.mapRecords encode).RecordFiberAt observer
          (encode (context.recordAt observer actual)) alternative →
        ∃ original, context.RecordFiberAt observer (context.recordAt observer actual) original ∧
          context.valueAt original = context.valueAt alternative := by
  constructor
  · intro preserves alternative compatible
    let possible := fun value => ∃ original,
      context.RecordFiberAt observer (context.recordAt observer actual) original ∧
        context.valueAt original = value
    have original : context.RecordConstrainsValueAt observer
        (context.recordAt observer actual) possible :=
      ⟨⟨actual, admitted, rfl⟩, fun configuration fiber => ⟨configuration, fiber, rfl⟩⟩
    exact ((preserves possible).mpr original).2 alternative compatible
  · intro represented property
    constructor
    · rintro ⟨_, constrained⟩
      exact ⟨⟨actual, admitted, rfl⟩, fun configuration fiber =>
        constrained configuration ⟨fiber.1, congrArg encode fiber.2⟩⟩
    · rintro ⟨_, constrained⟩
      refine ⟨⟨actual, admitted, rfl⟩, ?_⟩
      intro alternative compatible
      obtain ⟨original, fiber, sameValue⟩ := represented alternative compatible
      exact sameValue ▸ constrained original fiber

end RecordAccessContext

end PhysicsLogic.Philosophy.Measurement
