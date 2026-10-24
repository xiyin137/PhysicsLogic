import PhysicsLogic.Philosophy.Evidence

/-!
# Calibrated and Controlled Experimental Inference

Experimental arguments commonly combine a calibrated target readout with
control observations, exclusions of selected alternatives, and a separate
physical interpretation. These steps are logically distinct. In particular,
performing a calibration does not establish arbitrary accuracy, observing a
control result does not by itself exclude an alternative, excluding a
selected family does not exclude every considered alternative, and detecting
a phenomenon does not uniquely identify it.

The context below is deliberately neutral about apparatus, dynamics,
statistics, and the physical meaning of a readout. Paper-local calculations
supply those relations and the explicit interpretation and detection bridges.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.ExperimentalInference

open PhysicsLogic.Philosophy.Evidence

universe
  uExperiment uCalibration uControl uRecord uReadout uControlResult
  uAlternative uPhenomenon uRegime uModel

/-- Proof-free relation families for one selected experimental problem. -/
structure ExperimentalInferenceContext
    (Experiment : Type uExperiment) (Calibration : Type uCalibration)
    (Control : Type uControl) (Record : Type uRecord)
    (Readout : Type uReadout) (ControlResult : Type uControlResult)
    (Alternative : Type uAlternative) (Phenomenon : Type uPhenomenon)
    (Regime : Type uRegime) where
  experimentAdmissibleAt : Experiment -> Regime -> Prop
  calibrationPerformedAt : Calibration -> Experiment -> Regime -> Prop
  calibrationAppliesToAt :
    Calibration -> Experiment -> Record -> Regime -> Prop
  recordObtainedAt : Experiment -> Record -> Regime -> Prop
  recordIndicatesAt : Record -> Readout -> Regime -> Prop
  controlResultObservedAt :
    Control -> ControlResult -> Experiment -> Regime -> Prop
  alternativeConsideredAt :
    Alternative -> Experiment -> Readout -> Regime -> Prop
  controlExcludesAlternativeAt :
    Control -> ControlResult -> Alternative -> Experiment -> Readout ->
      Regime -> Prop
  interpretationAdmissibleAt :
    Record -> Readout -> Phenomenon -> Regime -> Prop
  phenomenonDetectedAt : Phenomenon -> Regime -> Prop

namespace ExperimentalInferenceContext

variable
  {Experiment : Type uExperiment} {Calibration : Type uCalibration}
  {Control : Type uControl} {Record : Type uRecord}
  {Readout : Type uReadout} {ControlResult : Type uControlResult}
  {Alternative : Type uAlternative} {Phenomenon : Type uPhenomenon}
  {Regime : Type uRegime}

/--
The experiment is admissible, the declared calibration was performed and
applies to the target record, and that record supplies the selected readout.
-/
def CalibratedReadoutAt
    (context : ExperimentalInferenceContext
      Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Regime)
    (experiment : Experiment) (calibration : Calibration)
    (record : Record) (readout : Readout) (regime : Regime) : Prop :=
  context.experimentAdmissibleAt experiment regime /\
    context.calibrationPerformedAt calibration experiment regime /\
      context.calibrationAppliesToAt
          calibration experiment record regime /\
        context.recordObtainedAt experiment record regime /\
          context.recordIndicatesAt record readout regime

/--
Accuracy is an additional paper-local standard. It is not built into the
meaning of calibration or indication.
-/
def AccurateCalibratedReadoutAt
    (context : ExperimentalInferenceContext
      Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Regime)
    (accurateAt : Record -> Readout -> Regime -> Prop)
    (experiment : Experiment) (calibration : Calibration)
    (record : Record) (readout : Readout) (regime : Regime) : Prop :=
  context.CalibratedReadoutAt
      experiment calibration record readout regime /\
    accurateAt record readout regime

/-- A witnessed outcome of one paper-local control. -/
def ControlResultAt
    (context : ExperimentalInferenceContext
      Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Regime)
    (experiment : Experiment) (control : Control)
    (result : ControlResult) (regime : Regime) : Prop :=
  context.experimentAdmissibleAt experiment regime /\
    context.controlResultObservedAt control result experiment regime

/--
One considered alternative is excluded by a witnessed control result and an
explicit paper-local exclusion relation.
-/
def AlternativeExcludedByAt
    (context : ExperimentalInferenceContext
      Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Regime)
    (experiment : Experiment) (readout : Readout)
    (control : Control) (result : ControlResult)
    (alternative : Alternative) (regime : Regime) : Prop :=
  context.alternativeConsideredAt alternative experiment readout regime /\
    context.ControlResultAt experiment control result regime /\
      context.controlExcludesAlternativeAt
        control result alternative experiment readout regime

/-- A selected alternative family is nonempty and genuinely considered. -/
def SelectedAlternativeFamilyAt
    (context : ExperimentalInferenceContext
      Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Regime)
    (selected : Alternative -> Prop) (experiment : Experiment)
    (readout : Readout) (regime : Regime) : Prop :=
  (exists alternative, selected alternative) /\
    forall alternative,
      selected alternative ->
        context.alternativeConsideredAt
          alternative experiment readout regime

/-- Every selected alternative has an explicit excluding control witness. -/
def SelectedAlternativesExcludedAt
    (context : ExperimentalInferenceContext
      Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Regime)
    (selected : Alternative -> Prop) (experiment : Experiment)
    (readout : Readout) (regime : Regime) : Prop :=
  context.SelectedAlternativeFamilyAt selected experiment readout regime /\
    forall alternative,
      selected alternative ->
        exists control result,
          context.AlternativeExcludedByAt
            experiment readout control result alternative regime

/-- Every considered alternative, not merely a selected subset, is excluded. -/
def EveryConsideredAlternativeExcludedAt
    (context : ExperimentalInferenceContext
      Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Regime)
    (experiment : Experiment) (readout : Readout)
    (regime : Regime) : Prop :=
  forall alternative,
    context.alternativeConsideredAt alternative experiment readout regime ->
      exists control result,
        context.AlternativeExcludedByAt
          experiment readout control result alternative regime

/-- A considered alternative for which no observed control supplies exclusion. -/
def AlternativeRemainsOpenAt
    (context : ExperimentalInferenceContext
      Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Regime)
    (alternative : Alternative) (experiment : Experiment)
    (readout : Readout) (regime : Regime) : Prop :=
  context.alternativeConsideredAt alternative experiment readout regime /\
    forall control result,
      context.ControlResultAt experiment control result regime ->
        Not (context.controlExcludesAlternativeAt
          control result alternative experiment readout regime)

/-- The selected family covers every alternative considered in this problem. -/
def SelectionCoversEveryConsideredAlternativeAt
    (context : ExperimentalInferenceContext
      Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Regime)
    (selected : Alternative -> Prop) (experiment : Experiment)
    (readout : Readout) (regime : Regime) : Prop :=
  forall alternative,
    context.alternativeConsideredAt alternative experiment readout regime ->
      selected alternative

/-- A calibrated readout together with explicit selected control exclusions. -/
def ControlledCalibratedReadoutAt
    (context : ExperimentalInferenceContext
      Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Regime)
    (selected : Alternative -> Prop) (experiment : Experiment)
    (calibration : Calibration) (record : Record) (readout : Readout)
    (regime : Regime) : Prop :=
  context.CalibratedReadoutAt
      experiment calibration record readout regime /\
    context.SelectedAlternativesExcludedAt
      selected experiment readout regime

/--
Paper-local physics interprets the complete controlled readout as the
selected phenomenon. This implication remains an explicit input.
-/
def InterpretationCalculationAt
    (context : ExperimentalInferenceContext
      Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Regime)
    (selected : Alternative -> Prop) (experiment : Experiment)
    (calibration : Calibration) (record : Record) (readout : Readout)
    (phenomenon : Phenomenon) (regime : Regime) : Prop :=
  context.ControlledCalibratedReadoutAt
      selected experiment calibration record readout regime ->
    context.interpretationAdmissibleAt
      record readout phenomenon regime

/-- The explicit bridge from admissible interpretation to physical detection. -/
def DetectionBridgeAt
    (context : ExperimentalInferenceContext
      Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Regime)
    (record : Record) (readout : Readout)
    (phenomenon : Phenomenon) (regime : Regime) : Prop :=
  context.interpretationAdmissibleAt
      record readout phenomenon regime ->
    context.phenomenonDetectedAt phenomenon regime

/--
Established detection retains the calibrated readout, selected control
exclusions, interpretation, and final physical detection claim.
-/
def EstablishedControlledDetectionAt
    (context : ExperimentalInferenceContext
      Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Regime)
    (selected : Alternative -> Prop) (experiment : Experiment)
    (calibration : Calibration) (record : Record) (readout : Readout)
    (phenomenon : Phenomenon) (regime : Regime) : Prop :=
  context.ControlledCalibratedReadoutAt
      selected experiment calibration record readout regime /\
    context.interpretationAdmissibleAt
        record readout phenomenon regime /\
      context.phenomenonDetectedAt phenomenon regime

/--
Unique identification requires every admissible interpretation of this
record and readout to select the same phenomenon.
-/
def UniquelyIdentifiesPhenomenonAt
    (context : ExperimentalInferenceContext
      Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Regime)
    (record : Record) (readout : Readout)
    (phenomenon : Phenomenon) (regime : Regime) : Prop :=
  context.interpretationAdmissibleAt
      record readout phenomenon regime /\
    forall other,
      context.interpretationAdmissibleAt record readout other regime ->
        other = phenomenon

theorem selected_exclusion_closes_each_selected_alternative
    (context : ExperimentalInferenceContext
      Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Regime)
    (selected : Alternative -> Prop) (experiment : Experiment)
    (readout : Readout) (regime : Regime)
    (excluded : context.SelectedAlternativesExcludedAt
      selected experiment readout regime)
    (alternative : Alternative) (selectedAlternative : selected alternative) :
    Not (context.AlternativeRemainsOpenAt
      alternative experiment readout regime) := by
  intro remainsOpen
  obtain ⟨control, result, exclusion⟩ :=
    excluded.2 alternative selectedAlternative
  exact
    (remainsOpen.2 control result exclusion.2.1) exclusion.2.2

theorem selected_exclusions_with_coverage_yield_exhaustive_exclusion
    (context : ExperimentalInferenceContext
      Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Regime)
    (selected : Alternative -> Prop) (experiment : Experiment)
    (readout : Readout) (regime : Regime)
    (excluded : context.SelectedAlternativesExcludedAt
      selected experiment readout regime)
    (covers : context.SelectionCoversEveryConsideredAlternativeAt
      selected experiment readout regime) :
    context.EveryConsideredAlternativeExcludedAt
      experiment readout regime := by
  intro alternative considered
  exact excluded.2 alternative (covers alternative considered)

theorem controlled_calibrated_readout_with_bridges_establishes_detection
    (context : ExperimentalInferenceContext
      Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Regime)
    (selected : Alternative -> Prop) (experiment : Experiment)
    (calibration : Calibration) (record : Record) (readout : Readout)
    (phenomenon : Phenomenon) (regime : Regime)
    (controlled : context.ControlledCalibratedReadoutAt
      selected experiment calibration record readout regime)
    (interpretation : context.InterpretationCalculationAt
      selected experiment calibration record readout phenomenon regime)
    (detection : context.DetectionBridgeAt
      record readout phenomenon regime) :
    context.EstablishedControlledDetectionAt
      selected experiment calibration record readout phenomenon regime := by
  have admissible := interpretation controlled
  exact ⟨controlled, admissible, detection admissible⟩

variable {Model : Type uModel}

/-- Explicit transfer from controlled detection to support for one model. -/
def ControlledDetectionSupportsModelAt
    (context : ExperimentalInferenceContext
      Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Regime)
    (evidence : ModelEvidenceContext Model Record Regime)
    (selected : Alternative -> Prop) (experiment : Experiment)
    (calibration : Calibration) (record : Record) (readout : Readout)
    (phenomenon : Phenomenon) (model : Model) (regime : Regime) : Prop :=
  context.EstablishedControlledDetectionAt
      selected experiment calibration record readout phenomenon regime ->
    evidence.SupportsModel record model regime

/-- Explicit transfer from controlled detection to failure of rival support. -/
def ControlledDetectionDoesNotSupportModelAt
    (context : ExperimentalInferenceContext
      Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Regime)
    (evidence : ModelEvidenceContext Model Record Regime)
    (selected : Alternative -> Prop) (experiment : Experiment)
    (calibration : Calibration) (record : Record) (readout : Readout)
    (phenomenon : Phenomenon) (model : Model) (regime : Regime) : Prop :=
  context.EstablishedControlledDetectionAt
      selected experiment calibration record readout phenomenon regime ->
    Not (evidence.SupportsModel record model regime)

theorem controlled_detection_discriminates_models_through_explicit_bridges
    (context : ExperimentalInferenceContext
      Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Regime)
    (evidence : ModelEvidenceContext Model Record Regime)
    (selected : Alternative -> Prop) (experiment : Experiment)
    (calibration : Calibration) (record : Record) (readout : Readout)
    (phenomenon : Phenomenon) (supported excluded : Model) (regime : Regime)
    (detection : context.EstablishedControlledDetectionAt
      selected experiment calibration record readout phenomenon regime)
    (supportBridge : context.ControlledDetectionSupportsModelAt
      evidence selected experiment calibration record readout phenomenon
        supported regime)
    (nonSupportBridge : context.ControlledDetectionDoesNotSupportModelAt
      evidence selected experiment calibration record readout phenomenon
        excluded regime) :
    evidence.Discriminates record supported excluded regime :=
  Or.inl ⟨supportBridge detection, nonSupportBridge detection⟩

namespace Countermodels

inductive TestAlternative where
  | selected
  | retained
  | control
deriving DecidableEq

inductive TestPhenomenon where
  | target
  | rival
  | control
deriving DecidableEq

inductive TestExperiment where
  | selected
  | control
deriving DecidableEq

inductive TestCalibration where
  | selected
  | control
deriving DecidableEq

inductive TestControl where
  | selected
  | control
deriving DecidableEq

inductive TestRecord where
  | selected
  | control
deriving DecidableEq

inductive TestReadout where
  | selected
  | control
deriving DecidableEq

inductive TestControlResult where
  | selected
  | control
deriving DecidableEq

inductive TestRegime where
  | selected
  | control
deriving DecidableEq

def selectiveExperiment :
    ExperimentalInferenceContext
      TestExperiment TestCalibration TestControl TestRecord TestReadout
        TestControlResult TestAlternative TestPhenomenon TestRegime where
  experimentAdmissibleAt
    | .selected, .selected => True
    | .control, .control => True
    | _, _ => False
  calibrationPerformedAt
    | .selected, .selected, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  calibrationAppliesToAt
    | .selected, .selected, .selected, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  recordObtainedAt
    | .selected, .selected, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  recordIndicatesAt
    | .selected, .selected, .selected => True
    | .control, .control, .control => True
    | _, _, _ => False
  controlResultObservedAt
    | .selected, .selected, .selected, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  alternativeConsideredAt
    | .selected, .selected, .selected, .selected => True
    | .retained, .selected, .selected, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  controlExcludesAlternativeAt
    | .selected, .selected, .selected, .selected, .selected, .selected => True
    | .control, .control, .control, .control, .control, .control => True
    | _, _, _, _, _, _ => False
  interpretationAdmissibleAt
    | .selected, .selected, .target, .selected => True
    | .selected, .selected, .rival, .selected => True
    | .control, .control, .control, .control => True
    | _, _, _, _ => False
  phenomenonDetectedAt
    | .target, .selected => True
    | .control, .control => True
    | _, _ => False

def selectedAlternative (alternative : TestAlternative) : Prop :=
  alternative = .selected

def noAccuracy : TestRecord -> TestReadout -> TestRegime -> Prop
  | .control, .control, .control => True
  | _, _, _ => False

theorem calibrated_readout_is_available :
    selectiveExperiment.CalibratedReadoutAt
      .selected .selected .selected .selected .selected :=
  ⟨trivial, trivial, trivial, trivial, trivial⟩

theorem calibration_and_indication_do_not_establish_arbitrary_accuracy :
    selectiveExperiment.CalibratedReadoutAt
        .selected .selected .selected .selected .selected /\
      Not (selectiveExperiment.AccurateCalibratedReadoutAt
        noAccuracy .selected .selected .selected .selected .selected) := by
  constructor
  · exact calibrated_readout_is_available
  · intro accurate
    exact accurate.2

theorem observed_control_result_does_not_exclude_every_alternative :
    selectiveExperiment.ControlResultAt
        .selected .selected .selected .selected /\
      selectiveExperiment.alternativeConsideredAt
          .retained .selected .selected .selected /\
        Not (selectiveExperiment.AlternativeExcludedByAt
          .selected .selected .selected .selected .retained .selected) := by
  refine ⟨⟨trivial, trivial⟩, trivial, ?_⟩
  intro excluded
  cases excluded.2.2

theorem selected_alternatives_are_excluded :
    selectiveExperiment.SelectedAlternativesExcludedAt
      selectedAlternative .selected .selected .selected := by
  constructor
  · constructor
    · exact ⟨.selected, rfl⟩
    · intro alternative selected
      subst alternative
      exact trivial
  · intro alternative selected
    subst alternative
    exact ⟨.selected, .selected, trivial, ⟨trivial, trivial⟩, trivial⟩

theorem selected_exclusion_does_not_exclude_every_considered_alternative :
    selectiveExperiment.SelectedAlternativesExcludedAt
        selectedAlternative .selected .selected .selected /\
      Not (selectiveExperiment.EveryConsideredAlternativeExcludedAt
        .selected .selected .selected) := by
  constructor
  · exact selected_alternatives_are_excluded
  · intro exhaustive
    obtain ⟨observedControl, result, excluded⟩ :=
      exhaustive .retained trivial
    cases observedControl <;> cases result <;> exact excluded.2.2

theorem selected_controlled_readout_is_established :
    selectiveExperiment.ControlledCalibratedReadoutAt
      selectedAlternative .selected .selected .selected .selected .selected :=
  ⟨calibrated_readout_is_available, selected_alternatives_are_excluded⟩

theorem selected_detection_is_established :
    selectiveExperiment.EstablishedControlledDetectionAt
      selectedAlternative .selected .selected .selected .selected
        .target .selected :=
  selectiveExperiment
    |>.controlled_calibrated_readout_with_bridges_establishes_detection
      selectedAlternative .selected .selected .selected .selected
        .target .selected
        selected_controlled_readout_is_established
        (by intro controlled; trivial)
        (by intro admissible; trivial)

theorem controlled_detection_does_not_uniquely_identify_phenomenon :
    selectiveExperiment.EstablishedControlledDetectionAt
        selectedAlternative .selected .selected .selected .selected
          .target .selected /\
      Not (selectiveExperiment.UniquelyIdentifiesPhenomenonAt
        .selected .selected .target .selected) := by
  constructor
  · exact selected_detection_is_established
  · intro unique
    have equality := unique.2 .rival trivial
    cases equality

theorem experimental_roles_distinguish_experiments_calibrations_controls_records_and_phenomena :
    selectiveExperiment.AccurateCalibratedReadoutAt
        noAccuracy .control .control .control .control .control /\
      selectiveExperiment.AlternativeExcludedByAt
          .control .control .control .control .control .control /\
        selectiveExperiment.interpretationAdmissibleAt
            .control .control .control .control /\
          selectiveExperiment.phenomenonDetectedAt .control .control /\
            Not (selectiveExperiment.calibrationPerformedAt
              .selected .control .control) /\
              Not (selectiveExperiment.recordObtainedAt
                .selected .control .selected) := by
  refine ⟨⟨⟨trivial, trivial, trivial, trivial, trivial⟩, trivial⟩,
    ⟨trivial, ⟨trivial, trivial⟩, trivial⟩, trivial, trivial, ?_, ?_⟩
  · exact id
  · exact id

end Countermodels

end ExperimentalInferenceContext

end PhysicsLogic.Paradigm.ExperimentalInference
