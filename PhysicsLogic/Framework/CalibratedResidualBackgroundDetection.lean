import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.Measurement
import PhysicsLogic.Philosophy.OperationalValue
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ExperimentalInference
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Calibrated Residual-Background Detection

Penzias-Wilson 1965 and Fixsen et al. 1996 independently use the same narrow
observational inference. A selected instrument records a signal and is
calibrated against a selected reference. A paper-local analysis separates a
candidate background component from selected contaminants, assigns its
uncertainty, and checks its stability under selected instrumental or analysis
variations. If the selected contaminants remain insufficient and a separate
interpretive calculation licenses detection, the selected background
component is detected in the declared regime.

Both papers also use the selected observation as an implemented and performed
measurement procedure whose selected raw signal records a paper-local
represented temperature assignment. The shared operational adapter retains
that common shell but requires each paper to supply its own quantity
representation and faithfulness bridge before a physical value is established.

The framework does not define antenna temperature, microwave radiation,
blackbody spectra, Galactic dust, atmospheric emission, Planck functions,
spectral distortions, the hot Big Bang, or any particular instrument.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.Measurement
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Philosophy.MathematicsAndNature
open PhysicsLogic.Philosophy.Observability
open PhysicsLogic.Philosophy.OperationalValue
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ExperimentalInference
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uInstrument uObservation uReference uRawSignal uBackground
  uContaminants uCheckSuite uUncertainty uRegime uTheory uWorld
  uMathematicalQuantity uPhysicalValue uMathematicalValue uDerivation

/--
The experimental unit exposed to the neutral inference layer. An observation
alone is not an experiment: the selected instrument and the observation it
produces remain independently visible at the adapter boundary.
-/
structure CalibratedResidualExperimentalRun
    (Instrument : Type uInstrument)
    (Observation : Type uObservation) where
  instrument : Instrument
  observation : Observation

/--
The procedure used by both calibrated-background clients is an observation
selected for measurement. Instrument implementation and performance remain
separate relations in the operational contexts below.
-/
structure CalibratedResidualObservationProcedure
    (Observation : Type uObservation) where
  observation : Observation

/-- Proof-free selected data and relation families used by the repeated route. -/
structure CalibratedResidualBackgroundModel
    (Description : Type uDescription)
    (Instrument : Type uInstrument)
    (Observation : Type uObservation)
    (Reference : Type uReference)
    (RawSignal : Type uRawSignal)
    (Background : Type uBackground)
    (Contaminants : Type uContaminants)
    (CheckSuite : Type uCheckSuite)
    (Uncertainty : Type uUncertainty)
    (Regime : Type uRegime) where
  description : Description
  instrument : Instrument
  observation : Observation
  calibrationReference : Reference
  rawSignal : RawSignal
  backgroundSignal : Background
  contaminants : Contaminants
  checkSuite : CheckSuite
  uncertainty : Uncertainty
  regime : Regime
  validAt : Description -> Regime -> Prop
  instrumentObservesAt : Instrument -> Observation -> Regime -> Prop
  calibrationReferenceUsedAt : Reference -> Instrument -> Regime -> Prop
  rawSignalRecordedAt : Observation -> RawSignal -> Regime -> Prop
  contaminantsSelectedAt : Contaminants -> Observation -> Regime -> Prop
  checkSuiteSelectedAt : CheckSuite -> Observation -> Regime -> Prop
  calibrationCalculatedAt :
    Instrument -> Reference -> RawSignal -> Uncertainty -> Regime -> Prop
  backgroundSeparatedAt :
    RawSignal -> Contaminants -> Background -> Regime -> Prop
  uncertaintyAssignedAt : Background -> Uncertainty -> Regime -> Prop
  checksAppliedAt : CheckSuite -> Instrument -> Observation -> Regime -> Prop
  residualStableAcrossChecksAt :
    Background -> CheckSuite -> Uncertainty -> Regime -> Prop
  selectedContaminantsInsufficientAt :
    Contaminants -> Background -> Uncertainty -> Regime -> Prop
  detectionInterpretationAdmissibleAt :
    Background -> Observation -> Regime -> Prop
  backgroundDetectedAt : Background -> Regime -> Prop

/-- Selected observational evidence on the source side of an explanation. -/
structure CalibratedResidualBackgroundConstraint
    (Description : Type uDescription)
    (Instrument : Type uInstrument)
    (Observation : Type uObservation)
    (Reference : Type uReference)
    (RawSignal : Type uRawSignal)
    (Background : Type uBackground)
    (Contaminants : Type uContaminants)
    (CheckSuite : Type uCheckSuite)
    (Uncertainty : Type uUncertainty)
    (Regime : Type uRegime) where
  description : Description
  instrument : Instrument
  observation : Observation
  calibrationReference : Reference
  rawSignal : RawSignal
  backgroundSignal : Background
  contaminants : Contaminants
  checkSuite : CheckSuite
  uncertainty : Uncertainty
  regime : Regime

/-- A common evidence constraint paired with one paper-local derivation. -/
structure CalibratedResidualBackgroundDerivationConstraint
    (Description : Type uDescription)
    (Instrument : Type uInstrument)
    (Observation : Type uObservation)
    (Reference : Type uReference)
    (RawSignal : Type uRawSignal)
    (Background : Type uBackground)
    (Contaminants : Type uContaminants)
    (CheckSuite : Type uCheckSuite)
    (Uncertainty : Type uUncertainty)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  evidenceConstraint : CalibratedResidualBackgroundConstraint
    Description Instrument Observation Reference RawSignal Background
      Contaminants CheckSuite Uncertainty Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/-- The selected background detected in the selected observational regime. -/
structure CalibratedResidualBackgroundPhenomenon
    (Background : Type uBackground) (Regime : Type uRegime) where
  backgroundSignal : Background
  regime : Regime

namespace CalibratedResidualBackgroundModel

variable
  {Description : Type uDescription}
  {Instrument : Type uInstrument}
  {Observation : Type uObservation}
  {Reference : Type uReference}
  {RawSignal : Type uRawSignal}
  {Background : Type uBackground}
  {Contaminants : Type uContaminants}
  {CheckSuite : Type uCheckSuite}
  {Uncertainty : Type uUncertainty}
  {Regime : Type uRegime}

/-- Exact selected observational setup before any analysis is imported. -/
def SelectedSetup
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) : Prop :=
  model.validAt model.description model.regime ∧
    model.instrumentObservesAt
        model.instrument model.observation model.regime ∧
      model.calibrationReferenceUsedAt
          model.calibrationReference model.instrument model.regime ∧
        model.rawSignalRecordedAt
            model.observation model.rawSignal model.regime ∧
          model.contaminantsSelectedAt
              model.contaminants model.observation model.regime ∧
            model.checkSuiteSelectedAt
              model.checkSuite model.observation model.regime

/-- Paper-local calibration calculation with an explicit uncertainty output. -/
def CalibrationCalculation
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) : Prop :=
  model.SelectedSetup ->
    model.calibrationCalculatedAt
      model.instrument model.calibrationReference model.rawSignal
        model.uncertainty model.regime

/-- Paper-local subtraction, template fit, or component-separation calculation. -/
def ComponentSeparationCalculation
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) : Prop :=
  model.SelectedSetup ->
    model.calibrationCalculatedAt
        model.instrument model.calibrationReference model.rawSignal
          model.uncertainty model.regime ->
      model.backgroundSeparatedAt
        model.rawSignal model.contaminants model.backgroundSignal model.regime

/-- Paper-local uncertainty assignment for the separated component. -/
def UncertaintyCalculation
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) : Prop :=
  model.SelectedSetup ->
    model.backgroundSeparatedAt
        model.rawSignal model.contaminants model.backgroundSignal model.regime ->
      model.uncertaintyAssignedAt
        model.backgroundSignal model.uncertainty model.regime

/--
Selected checks are actually applied, the residual remains stable within the
assigned uncertainty, and the selected contaminants remain insufficient.
-/
def RobustnessCalculation
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) : Prop :=
  model.SelectedSetup ->
    model.backgroundSeparatedAt
        model.rawSignal model.contaminants model.backgroundSignal model.regime ->
      model.uncertaintyAssignedAt
          model.backgroundSignal model.uncertainty model.regime ->
        model.checksAppliedAt
            model.checkSuite model.instrument model.observation model.regime ∧
          model.residualStableAcrossChecksAt
              model.backgroundSignal model.checkSuite model.uncertainty
                model.regime ∧
            model.selectedContaminantsInsufficientAt
              model.contaminants model.backgroundSignal model.uncertainty
                model.regime

/-- Separate paper-local interpretation of the complete residual evidence. -/
def DetectionInterpretationCalculation
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) : Prop :=
  model.backgroundSeparatedAt
      model.rawSignal model.contaminants model.backgroundSignal model.regime ->
    model.uncertaintyAssignedAt
        model.backgroundSignal model.uncertainty model.regime ->
      model.residualStableAcrossChecksAt
          model.backgroundSignal model.checkSuite model.uncertainty model.regime ->
        model.selectedContaminantsInsufficientAt
            model.contaminants model.backgroundSignal model.uncertainty
              model.regime ->
          model.detectionInterpretationAdmissibleAt
            model.backgroundSignal model.observation model.regime

/-- Final bridge from admissible interpretation to the scoped detection claim. -/
def DetectionBridgeCalculation
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) : Prop :=
  model.detectionInterpretationAdmissibleAt
      model.backgroundSignal model.observation model.regime ->
    model.backgroundDetectedAt model.backgroundSignal model.regime

def BackgroundDetected
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) : Prop :=
  model.backgroundDetectedAt model.backgroundSignal model.regime

def TechnicalRouteApplicable
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) : Prop :=
  model.SelectedSetup ∧
    model.CalibrationCalculation ∧
      model.ComponentSeparationCalculation ∧
        model.UncertaintyCalculation ∧
          model.RobustnessCalculation ∧
            model.DetectionInterpretationCalculation ∧
              model.DetectionBridgeCalculation

/--
Direct physical content of one completed calibrated residual-background
detection. The proposition drops exact context equality while retaining the
actual observational setup and every consumed output at one model. The
implication-valued calculations and bridges are reconstructed only after these
facts have been established.
-/
def NonvacuousCalibratedResidualBackgroundDetectionAt
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) : Prop :=
  model.SelectedSetup ∧
    model.calibrationCalculatedAt
        model.instrument model.calibrationReference model.rawSignal
          model.uncertainty model.regime ∧
      model.backgroundSeparatedAt
          model.rawSignal model.contaminants model.backgroundSignal
            model.regime ∧
        model.uncertaintyAssignedAt
            model.backgroundSignal model.uncertainty model.regime ∧
          model.checksAppliedAt
              model.checkSuite model.instrument model.observation model.regime ∧
            model.residualStableAcrossChecksAt
                model.backgroundSignal model.checkSuite model.uncertainty
                  model.regime ∧
              model.selectedContaminantsInsufficientAt
                  model.contaminants model.backgroundSignal model.uncertainty
                    model.regime ∧
                model.detectionInterpretationAdmissibleAt
                    model.backgroundSignal model.observation model.regime ∧
                  model.BackgroundDetected

/--
The selected reference is actually prepared, observed, and assigned the
recorded raw signal in the same instrument and regime. The response law is
restricted to that selected calibration run rather than every possible
apparatus or astrophysical observation.
-/
def toReferenceCalibrationContext
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) :
    ReferenceCalibrationContext
      Instrument Observation Reference Unit Observation Instrument
        Reference RawSignal RawSignal Regime where
  prepares := fun reference instrument observation regime =>
    reference = model.calibrationReference ∧
      instrument = model.instrument ∧ observation = model.observation ∧
        regime = model.regime ∧
          model.calibrationReferenceUsedAt reference instrument regime
  performs := fun procedure apparatus _ instrument preState postState record
      regime =>
    procedure = model.observation ∧ apparatus = model.instrument ∧
      instrument = model.instrument ∧ preState = model.observation ∧
        postState = model.observation ∧ record = model.rawSignal ∧
          regime = model.regime ∧
            model.instrumentObservesAt apparatus procedure regime ∧
              model.rawSignalRecordedAt procedure record regime ∧
                model.calibrationCalculatedAt
                  apparatus model.calibrationReference record
                    model.uncertainty regime
  recordIndicates := fun record reference value regime =>
    reference = model.calibrationReference ∧ regime = model.regime ∧
      value = record

/-- An established background route includes a real, faithful reference run. -/
theorem nonvacuous_detection_realizes_selected_reference_calibration
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime)
    (detection : model.NonvacuousCalibratedResidualBackgroundDetectionAt) :
    model.toReferenceCalibrationContext.CalibratedBy
      model.observation model.calibrationReference model.calibrationReference
        model.rawSignal model.instrument model.regime := by
  rcases detection with ⟨setup, calibrated, _remaining⟩
  rcases setup with ⟨_valid, observes, reference, recorded, _remaining⟩
  constructor
  · refine
      ⟨model.instrument, (), model.observation, model.observation,
        model.rawSignal, ?_, ?_, ?_⟩
    · exact ⟨rfl, rfl, rfl, rfl, reference⟩
    · exact
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, observes, recorded,
          calibrated⟩
    · exact ⟨rfl, rfl, rfl⟩
  · intro apparatus intervention preState postState record value _prepared
      performed
    rcases performed with
      ⟨_procedure, _apparatus, _instrument, _preState, _postState,
        recordedValue, _regime, _observes, _recorded, _calibrated⟩
    constructor
    · intro indicated
      exact indicated.2.2.trans recordedValue
    · intro equals
      exact ⟨rfl, rfl, equals.trans recordedValue.symm⟩

/-- The exact selected observational evidence constraint. -/
def selectedCalibratedResidualBackgroundConstraint
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) :
    CalibratedResidualBackgroundConstraint
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime where
  description := model.description
  instrument := model.instrument
  observation := model.observation
  calibrationReference := model.calibrationReference
  rawSignal := model.rawSignal
  backgroundSignal := model.backgroundSignal
  contaminants := model.contaminants
  checkSuite := model.checkSuite
  uncertainty := model.uncertainty
  regime := model.regime

/-- The selected evidence constraint paired with one paper-local derivation. -/
def selectedCalibratedResidualBackgroundDerivationConstraint
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    CalibratedResidualBackgroundDerivationConstraint
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime Derivation where
  evidenceConstraint := model.selectedCalibratedResidualBackgroundConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact detected-background phenomenon selected by this model. -/
def selectedCalibratedResidualBackgroundPhenomenon
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) :
    CalibratedResidualBackgroundPhenomenon Background Regime where
  backgroundSignal := model.backgroundSignal
  regime := model.regime

/-!
## Operational value

Penzias-Wilson 1965 and Fixsen et al. 1996 independently use the same
operational shell around the shared detection model: the selected observation
is the procedure, the selected instrument implements it, the selected raw
signal is its performed record, and the represented quantity is the selected
background. Their mathematical temperature functionals and physical-value
semantics remain paper-local through the supplied representation context.
-/

def toOperationalAccessContext
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) :
    OperationalAccessContext
      Observation Background
        (CalibratedResidualObservationProcedure Observation)
          Instrument Unit Regime where
  procedureMeasures := fun procedure background observation regime =>
    procedure.observation = observation /\
      background = model.backgroundSignal /\
        observation = model.observation /\
          regime = model.regime
  apparatusImplements := fun instrument procedure regime =>
    model.instrumentObservesAt instrument procedure.observation regime
  accessibleTo := fun _agent instrument regime =>
    instrument = model.instrument /\
      regime = model.regime

def toMeasurementPerformanceContext
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) :
    MeasurementPerformanceContext
      Observation Background
        (CalibratedResidualObservationProcedure Observation)
          Unit Regime where
  procedureMeasures := fun procedure background observation regime =>
    procedure.observation = observation /\
      background = model.backgroundSignal /\
        observation = model.observation /\
          regime = model.regime
  procedurePerformedBy := fun _agent procedure observation regime =>
    procedure.observation = observation /\
      model.rawSignalRecordedAt observation model.rawSignal regime

/--
Attach paper-local quantity representation to the operational content already
retained by the calibrated-background model. The representation is a
parameter because Penzias-Wilson and Fixsen use different mathematical
temperature functionals and different physical-temperature bridges.
-/
def toOperationalValueContext
    {MathematicalQuantity : Type uMathematicalQuantity}
    {PhysicalValue : Type uPhysicalValue}
    {MathematicalValue : Type uMathematicalValue}
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime)
    (quantityRepresentation :
      QuantityRepresentationContext
        Observation Background RawSignal Background MathematicalQuantity
          PhysicalValue MathematicalValue Regime) :
    OperationalValueContext
      Observation Background RawSignal Background MathematicalQuantity
        PhysicalValue MathematicalValue
          (CalibratedResidualObservationProcedure Observation)
            Instrument Unit Regime where
  quantityRepresentation := quantityRepresentation
  measurementAccess := model.toOperationalAccessContext
  measurementPerformance := model.toMeasurementPerformanceContext
  procedureRecordsMathematicalStateAt :=
    fun procedure rawSignal observation regime =>
      procedure.observation = observation /\
        observation = model.observation /\
          rawSignal = model.rawSignal /\
            regime = model.regime /\
              model.rawSignalRecordedAt observation rawSignal regime

/--
A completed detection and a paper-local represented assignment supply the
actual performed record required by the operational-value foundation. The
conclusion deliberately stops before physical-value establishment.
-/
theorem
    nonvacuous_detection_realizes_selected_recorded_measurement_assignment
    {MathematicalQuantity : Type uMathematicalQuantity}
    {PhysicalValue : Type uPhysicalValue}
    {MathematicalValue : Type uMathematicalValue}
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime)
    (quantityRepresentation :
      QuantityRepresentationContext
        Observation Background RawSignal Background MathematicalQuantity
          PhysicalValue MathematicalValue Regime)
    (mathematicalQuantity : MathematicalQuantity)
    (mathematicalValue : MathematicalValue)
    (physicalValue : PhysicalValue)
    (detection : model.NonvacuousCalibratedResidualBackgroundDetectionAt)
    (assignment :
      quantityRepresentation.AssignedRepresentedValueAt
        model.rawSignal model.backgroundSignal mathematicalQuantity
          model.backgroundSignal mathematicalValue physicalValue
            model.observation model.regime) :
    (model.toOperationalValueContext quantityRepresentation)
      |>.RecordedMeasurementAssignmentAt
        () model.rawSignal model.backgroundSignal
          mathematicalQuantity model.backgroundSignal mathematicalValue
            physicalValue model.observation model.regime := by
  refine
    ⟨⟨model.observation⟩, model.instrument, ?_, ?_, ?_, ?_, ?_, ?_,
      assignment⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact detection.1.2.1
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, detection.1.2.2.2.1⟩
  · exact ⟨rfl, rfl, rfl, rfl, detection.1.2.2.2.1⟩

/--
Faithfulness is the final independent bridge from the performed represented
assignment to an operationally established physical background value.
-/
theorem
    nonvacuous_detection_and_faithful_representation_establish_operational_value
    {MathematicalQuantity : Type uMathematicalQuantity}
    {PhysicalValue : Type uPhysicalValue}
    {MathematicalValue : Type uMathematicalValue}
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime)
    (quantityRepresentation :
      QuantityRepresentationContext
        Observation Background RawSignal Background MathematicalQuantity
          PhysicalValue MathematicalValue Regime)
    (mathematicalQuantity : MathematicalQuantity)
    (mathematicalValue : MathematicalValue)
    (physicalValue : PhysicalValue)
    (detection : model.NonvacuousCalibratedResidualBackgroundDetectionAt)
    (assignment :
      quantityRepresentation.AssignedRepresentedValueAt
        model.rawSignal model.backgroundSignal mathematicalQuantity
          model.backgroundSignal mathematicalValue physicalValue
            model.observation model.regime)
    (faithful :
      quantityRepresentation.FaithfullyRepresentsAt
        mathematicalQuantity model.backgroundSignal model.observation
          model.regime) :
    (model.toOperationalValueContext quantityRepresentation)
      |>.OperationallyEstablishedValueAt
        () model.rawSignal model.backgroundSignal
          mathematicalQuantity model.backgroundSignal mathematicalValue
            physicalValue model.observation model.regime := by
  apply
    faithful_recorded_measurement_establishes_operational_value
      (model.toOperationalValueContext
        quantityRepresentation)
      () model.rawSignal model.backgroundSignal
        mathematicalQuantity model.backgroundSignal mathematicalValue
          physicalValue model.observation model.regime
  · exact
      model.nonvacuous_detection_realizes_selected_recorded_measurement_assignment
        quantityRepresentation mathematicalQuantity
          mathematicalValue physicalValue detection assignment
  · exact faithful

/--
The narrow residual-background route realizes the neutral experimental
inference paradigm. The analysis check suite is the control, its assigned
uncertainty is the observed control result, and the selected contaminant
family is the explicitly scoped alternative.
-/
def selectedExperimentalRun
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) :
    CalibratedResidualExperimentalRun Instrument Observation :=
  ⟨model.instrument, model.observation⟩

def toExperimentalInferenceContext
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) :
    ExperimentalInferenceContext
      (CalibratedResidualExperimentalRun Instrument Observation)
        Reference CheckSuite RawSignal Background Uncertainty Contaminants
          Background Regime where
  experimentAdmissibleAt := fun experiment regime =>
    experiment.instrument = model.instrument /\
      experiment.observation = model.observation /\
        regime = model.regime /\
          model.validAt model.description regime /\
            model.instrumentObservesAt
              experiment.instrument experiment.observation regime
  calibrationPerformedAt := fun reference experiment regime =>
    reference = model.calibrationReference /\
      experiment.instrument = model.instrument /\
        experiment.observation = model.observation /\
          regime = model.regime /\
            model.calibrationReferenceUsedAt
                reference experiment.instrument regime /\
              model.calibrationCalculatedAt
                experiment.instrument reference model.rawSignal
                  model.uncertainty regime
  calibrationAppliesToAt := fun reference experiment rawSignal regime =>
    reference = model.calibrationReference /\
      experiment.instrument = model.instrument /\
        experiment.observation = model.observation /\
          rawSignal = model.rawSignal /\
            regime = model.regime /\
              model.calibrationCalculatedAt
                experiment.instrument reference rawSignal model.uncertainty
                  regime
  recordObtainedAt := fun experiment rawSignal regime =>
    experiment.instrument = model.instrument /\
      experiment.observation = model.observation /\
        rawSignal = model.rawSignal /\
          regime = model.regime /\
            model.rawSignalRecordedAt
              experiment.observation rawSignal regime
  recordIndicatesAt := fun rawSignal background regime =>
    rawSignal = model.rawSignal /\
      background = model.backgroundSignal /\
        regime = model.regime /\
          model.backgroundSeparatedAt
            rawSignal model.contaminants background regime
  controlResultObservedAt := fun checkSuite uncertainty experiment regime =>
    checkSuite = model.checkSuite /\
      uncertainty = model.uncertainty /\
        experiment.instrument = model.instrument /\
          experiment.observation = model.observation /\
            regime = model.regime /\
              model.checksAppliedAt
                  checkSuite experiment.instrument experiment.observation
                    regime /\
                model.residualStableAcrossChecksAt
                  model.backgroundSignal checkSuite uncertainty regime
  alternativeConsideredAt := fun contaminants experiment background regime =>
    contaminants = model.contaminants /\
      experiment.instrument = model.instrument /\
        experiment.observation = model.observation /\
          background = model.backgroundSignal /\
            regime = model.regime /\
              model.contaminantsSelectedAt
                contaminants experiment.observation regime
  controlExcludesAlternativeAt :=
    fun checkSuite uncertainty contaminants experiment background regime =>
      checkSuite = model.checkSuite /\
        uncertainty = model.uncertainty /\
          contaminants = model.contaminants /\
            experiment.instrument = model.instrument /\
              experiment.observation = model.observation /\
                background = model.backgroundSignal /\
                  regime = model.regime /\
                    model.selectedContaminantsInsufficientAt
                      contaminants background uncertainty regime
  interpretationAdmissibleAt := fun rawSignal background phenomenon regime =>
    rawSignal = model.rawSignal /\
      background = model.backgroundSignal /\
        phenomenon = model.backgroundSignal /\
          regime = model.regime /\
            model.detectionInterpretationAdmissibleAt
              phenomenon model.observation regime
  phenomenonDetectedAt := fun phenomenon regime =>
    phenomenon = model.backgroundSignal /\
      regime = model.regime /\
        model.backgroundDetectedAt phenomenon regime

def selectedExperimentalAlternative
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime)
    (contaminants : Contaminants) : Prop :=
  contaminants = model.contaminants

theorem selected_experimental_run_retains_instrument_and_observation
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) :
    model.selectedExperimentalRun.instrument = model.instrument /\
      model.selectedExperimentalRun.observation = model.observation :=
  ⟨rfl, rfl⟩

theorem technical_route_realizes_controlled_experimental_detection
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime)
    (route : model.TechnicalRouteApplicable) :
    model.toExperimentalInferenceContext.EstablishedControlledDetectionAt
      model.selectedExperimentalAlternative model.selectedExperimentalRun
        model.calibrationReference model.rawSignal model.backgroundSignal
          model.backgroundSignal model.regime := by
  rcases route with
    ⟨setup, calibrationCalculation, separationCalculation,
      uncertaintyCalculation, robustnessCalculation,
      interpretationCalculation, detectionBridge⟩
  have calibrated := calibrationCalculation setup
  have separated := separationCalculation setup calibrated
  have assigned := uncertaintyCalculation setup separated
  rcases robustnessCalculation setup separated assigned with
    ⟨checksApplied, stable, contaminantsInsufficient⟩
  have interpretationAdmissible :=
    interpretationCalculation separated assigned stable
      contaminantsInsufficient
  have detected := detectionBridge interpretationAdmissible
  have controlled :
      model.toExperimentalInferenceContext.ControlledCalibratedReadoutAt
        model.selectedExperimentalAlternative model.selectedExperimentalRun
          model.calibrationReference model.rawSignal model.backgroundSignal
            model.regime := by
    constructor
    · exact
        ⟨⟨rfl, rfl, rfl, setup.1, setup.2.1⟩,
          ⟨rfl, rfl, rfl, rfl, setup.2.2.1, calibrated⟩,
          ⟨rfl, rfl, rfl, rfl, rfl, calibrated⟩,
          ⟨rfl, rfl, rfl, rfl, setup.2.2.2.1⟩,
          ⟨rfl, rfl, rfl, separated⟩⟩
    · constructor
      · constructor
        · exact ⟨model.contaminants, rfl⟩
        · intro contaminants selected
          subst contaminants
          exact
            ⟨rfl, rfl, rfl, rfl, rfl, setup.2.2.2.2.1⟩
      · intro contaminants selected
        subst contaminants
        refine ⟨model.checkSuite, model.uncertainty, ?_⟩
        exact
          ⟨⟨rfl, rfl, rfl, rfl, rfl, setup.2.2.2.2.1⟩,
            ⟨⟨rfl, rfl, rfl, setup.1, setup.2.1⟩,
              ⟨rfl, rfl, rfl, rfl, rfl, checksApplied, stable⟩⟩,
            ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              contaminantsInsufficient⟩⟩
  exact
    model.toExperimentalInferenceContext
      |>.controlled_calibrated_readout_with_bridges_establishes_detection
        model.selectedExperimentalAlternative model.selectedExperimentalRun
          model.calibrationReference model.rawSignal model.backgroundSignal
            model.backgroundSignal model.regime controlled
              (by
                intro _controlled
                exact
                  ⟨rfl, rfl, rfl, rfl, interpretationAdmissible⟩)
              (by
                intro _admissible
                exact ⟨rfl, rfl, detected⟩)

end CalibratedResidualBackgroundModel

structure CalibratedResidualBackgroundTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (Instrument : Type uInstrument)
    (Observation : Type uObservation)
    (Reference : Type uReference)
    (RawSignal : Type uRawSignal)
    (Background : Type uBackground)
    (Contaminants : Type uContaminants)
    (CheckSuite : Type uCheckSuite)
    (Uncertainty : Type uUncertainty)
    (Regime : Type uRegime) where
  theory : Theory
  model : CalibratedResidualBackgroundModel
    Description Instrument Observation Reference RawSignal Background
      Contaminants CheckSuite Uncertainty Regime

structure CalibratedResidualBackgroundWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (Instrument : Type uInstrument)
    (Observation : Type uObservation)
    (Reference : Type uReference)
    (RawSignal : Type uRawSignal)
    (Background : Type uBackground)
    (Contaminants : Type uContaminants)
    (CheckSuite : Type uCheckSuite)
    (Uncertainty : Type uUncertainty)
    (Regime : Type uRegime) where
  world : World
  model : CalibratedResidualBackgroundModel
    Description Instrument Observation Reference RawSignal Background
      Contaminants CheckSuite Uncertainty Regime

inductive CalibratedResidualBackgroundClaim where
  | selectedCalibratedResidualBackgroundSemantics
  | selectedSetup
  | calibrationCalculation
  | calibratedSignal
  | componentSeparationCalculation
  | separatedBackground
  | uncertaintyCalculation
  | assignedUncertainty
  | robustnessCalculation
  | checksApplied
  | stableAcrossChecks
  | selectedContaminantsInsufficient
  | detectionInterpretationCalculation
  | detectionInterpretationAdmissible
  | detectionBridgeCalculation
  | backgroundDetected
  | routeApplicable
  | establishedBackgroundDetection
  | nonvacuousCalibratedResidualBackgroundDetection
deriving DecidableEq, Repr

structure CalibratedResidualBackgroundInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (Instrument : Type uInstrument)
    (Observation : Type uObservation)
    (Reference : Type uReference)
    (RawSignal : Type uRawSignal)
    (Background : Type uBackground)
    (Contaminants : Type uContaminants)
    (CheckSuite : Type uCheckSuite)
    (Uncertainty : Type uUncertainty)
    (Regime : Type uRegime) where
  theoryUsesCalibratedResidualBackgroundModel :
    Theory ->
      CalibratedResidualBackgroundModel
        Description Instrument Observation Reference RawSignal Background
          Contaminants CheckSuite Uncertainty Regime -> Prop
  calibratedResidualBackgroundModelRepresentsWorld :
    CalibratedResidualBackgroundModel
        Description Instrument Observation Reference RawSignal Background
          Contaminants CheckSuite Uncertainty Regime -> World -> Prop
  theoryClaim :
    Theory ->
      CalibratedResidualBackgroundModel
        Description Instrument Observation Reference RawSignal Background
          Contaminants CheckSuite Uncertainty Regime ->
            CalibratedResidualBackgroundClaim -> Prop
  physicalClaim :
    World ->
      CalibratedResidualBackgroundModel
        Description Instrument Observation Reference RawSignal Background
          Contaminants CheckSuite Uncertainty Regime ->
            CalibratedResidualBackgroundClaim -> Prop

structure CalibratedResidualBackgroundContext
    (Description : Type uDescription)
    (Instrument : Type uInstrument)
    (Observation : Type uObservation)
    (Reference : Type uReference)
    (RawSignal : Type uRawSignal)
    (Background : Type uBackground)
    (Contaminants : Type uContaminants)
    (CheckSuite : Type uCheckSuite)
    (Uncertainty : Type uUncertainty)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedInstrument : Instrument
  selectedObservation : Observation
  selectedCalibrationReference : Reference
  selectedRawSignal : RawSignal
  selectedBackgroundSignal : Background
  selectedContaminants : Contaminants
  selectedCheckSuite : CheckSuite
  selectedUncertainty : Uncertainty
  selectedRegime : Regime
  validity : ValidityContext Description Regime
  instrumentObservesAt : Instrument -> Observation -> Regime -> Prop
  calibrationReferenceUsedAt : Reference -> Instrument -> Regime -> Prop
  rawSignalRecordedAt : Observation -> RawSignal -> Regime -> Prop
  contaminantsSelectedAt : Contaminants -> Observation -> Regime -> Prop
  checkSuiteSelectedAt : CheckSuite -> Observation -> Regime -> Prop
  calibrationCalculatedAt :
    Instrument -> Reference -> RawSignal -> Uncertainty -> Regime -> Prop
  backgroundSeparatedAt :
    RawSignal -> Contaminants -> Background -> Regime -> Prop
  uncertaintyAssignedAt : Background -> Uncertainty -> Regime -> Prop
  checksAppliedAt : CheckSuite -> Instrument -> Observation -> Regime -> Prop
  residualStableAcrossChecksAt :
    Background -> CheckSuite -> Uncertainty -> Regime -> Prop
  selectedContaminantsInsufficientAt :
    Contaminants -> Background -> Uncertainty -> Regime -> Prop
  detectionInterpretationAdmissibleAt :
    Background -> Observation -> Regime -> Prop
  backgroundDetectedAt : Background -> Regime -> Prop

namespace CalibratedResidualBackgroundContext

variable
  {Description : Type uDescription}
  {Instrument : Type uInstrument}
  {Observation : Type uObservation}
  {Reference : Type uReference}
  {RawSignal : Type uRawSignal}
  {Background : Type uBackground}
  {Contaminants : Type uContaminants}
  {CheckSuite : Type uCheckSuite}
  {Uncertainty : Type uUncertainty}
  {Regime : Type uRegime}
  (context : CalibratedResidualBackgroundContext
    Description Instrument Observation Reference RawSignal Background
      Contaminants CheckSuite Uncertainty Regime)

def modelAt
    (description : Description)
    (instrument : Instrument)
    (observation : Observation)
    (calibrationReference : Reference)
    (rawSignal : RawSignal)
    (backgroundSignal : Background)
    (contaminants : Contaminants)
    (checkSuite : CheckSuite)
    (uncertainty : Uncertainty)
    (regime : Regime) :
    CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime where
  description := description
  instrument := instrument
  observation := observation
  calibrationReference := calibrationReference
  rawSignal := rawSignal
  backgroundSignal := backgroundSignal
  contaminants := contaminants
  checkSuite := checkSuite
  uncertainty := uncertainty
  regime := regime
  validAt := context.validity.validAt
  instrumentObservesAt := context.instrumentObservesAt
  calibrationReferenceUsedAt := context.calibrationReferenceUsedAt
  rawSignalRecordedAt := context.rawSignalRecordedAt
  contaminantsSelectedAt := context.contaminantsSelectedAt
  checkSuiteSelectedAt := context.checkSuiteSelectedAt
  calibrationCalculatedAt := context.calibrationCalculatedAt
  backgroundSeparatedAt := context.backgroundSeparatedAt
  uncertaintyAssignedAt := context.uncertaintyAssignedAt
  checksAppliedAt := context.checksAppliedAt
  residualStableAcrossChecksAt := context.residualStableAcrossChecksAt
  selectedContaminantsInsufficientAt :=
    context.selectedContaminantsInsufficientAt
  detectionInterpretationAdmissibleAt :=
    context.detectionInterpretationAdmissibleAt
  backgroundDetectedAt := context.backgroundDetectedAt

/--
The unique residual-background model fixed by the context's ten selected
observational objects and all fourteen route-used relation families.
-/
def selectedModel :
    CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime :=
  context.modelAt context.selectedDescription context.selectedInstrument
    context.selectedObservation context.selectedCalibrationReference
      context.selectedRawSignal context.selectedBackgroundSignal
        context.selectedContaminants context.selectedCheckSuite
          context.selectedUncertainty context.selectedRegime

def SelectedCalibratedResidualBackgroundSemanticsAt
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) : Prop :=
  model = context.selectedModel

/-- Exact selected pre-analysis inputs, with no residual or detection output. -/
def SelectedCalibratedResidualBackgroundSetupAt
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) : Prop :=
  context.SelectedCalibratedResidualBackgroundSemanticsAt model ∧
    model.SelectedSetup

def RouteApplicableAt
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) : Prop :=
  context.SelectedCalibratedResidualBackgroundSemanticsAt model ∧
    model.TechnicalRouteApplicable

/--
Established detection retaining every exact output of the selected route.
The final detection proposition alone is deliberately not enough.
-/
def EstablishedCalibratedResidualBackgroundDetectionAt
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) : Prop :=
  context.SelectedCalibratedResidualBackgroundSemanticsAt model ∧
    model.NonvacuousCalibratedResidualBackgroundDetectionAt

/-!
The ordinary explanation requires the exact selected technical route. Its
phenomenon is the direct nonvacuous calibrated detection, rather than the bare
final detection label.
-/
def toStructuralExplanationContext
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) :
    StructuralExplanationContext
      (CalibratedResidualBackgroundModel
        Description Instrument Observation Reference RawSignal Background
          Contaminants CheckSuite Uncertainty Regime)
      (CalibratedResidualBackgroundConstraint
        Description Instrument Observation Reference RawSignal Background
          Contaminants CheckSuite Uncertainty Regime)
      (CalibratedResidualBackgroundPhenomenon Background Regime)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint = model.selectedCalibratedResidualBackgroundConstraint ∧
        scope = () ∧ context.RouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedCalibratedResidualBackgroundPhenomenon ∧
        scope = () ∧
          candidate.NonvacuousCalibratedResidualBackgroundDetectionAt

/-- Structural explanation of one selected calibrated background detection. -/
def DirectStructuralCalibratedResidualBackgroundExplanationAt
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedCalibratedResidualBackgroundPhenomenon ()

/-!
The source-sensitive explanation retains the same detected-background
phenomenon while additionally requiring a typed paper-local evidence route.
-/
def toSourceSensitiveStructuralExplanationContext
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (CalibratedResidualBackgroundModel
        Description Instrument Observation Reference RawSignal Background
          Contaminants CheckSuite Uncertainty Regime)
      (CalibratedResidualBackgroundDerivationConstraint
        Description Instrument Observation Reference RawSignal Background
          Contaminants CheckSuite Uncertainty Regime Derivation)
      (CalibratedResidualBackgroundPhenomenon Background Regime)
      Unit where
  satisfies := fun candidate constraint scope =>
    candidate = model ∧
      constraint =
          model.selectedCalibratedResidualBackgroundDerivationConstraint
            sourceDerivation derivationObtains ∧
        scope = () ∧
          derivationObtains sourceDerivation ∧
            context.RouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon scope =>
    candidate = model ∧
      phenomenon = model.selectedCalibratedResidualBackgroundPhenomenon ∧
        scope = () ∧
          candidate.NonvacuousCalibratedResidualBackgroundDetectionAt

/-- Source-sensitive explanation of one calibrated background detection. -/
def DirectSourceStructuralCalibratedResidualBackgroundExplanationAt
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedCalibratedResidualBackgroundPhenomenon ()

theorem established_detection_iff_selected_nonvacuous
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) :
    context.EstablishedCalibratedResidualBackgroundDetectionAt model ↔
      context.SelectedCalibratedResidualBackgroundSemanticsAt model ∧
        model.NonvacuousCalibratedResidualBackgroundDetectionAt :=
  Iff.rfl

def calibratedResidualBackgroundTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) :
    CalibratedResidualBackgroundTheory
      Theory Description Instrument Observation Reference RawSignal
        Background Contaminants CheckSuite Uncertainty Regime :=
  ⟨theory, model⟩

def calibratedResidualBackgroundWorldAt
    {World : Type uWorld}
    (world : World)
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) :
    CalibratedResidualBackgroundWorld
      World Description Instrument Observation Reference RawSignal
        Background Contaminants CheckSuite Uncertainty Regime :=
  ⟨world, model⟩

def ClaimHoldsAt
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) :
    CalibratedResidualBackgroundClaim -> Prop
  | .selectedCalibratedResidualBackgroundSemantics =>
      context.SelectedCalibratedResidualBackgroundSemanticsAt model
  | .selectedSetup => model.SelectedSetup
  | .calibrationCalculation => model.CalibrationCalculation
  | .calibratedSignal =>
      model.calibrationCalculatedAt
        model.instrument model.calibrationReference model.rawSignal
          model.uncertainty model.regime
  | .componentSeparationCalculation => model.ComponentSeparationCalculation
  | .separatedBackground =>
      model.backgroundSeparatedAt
        model.rawSignal model.contaminants model.backgroundSignal model.regime
  | .uncertaintyCalculation => model.UncertaintyCalculation
  | .assignedUncertainty =>
      model.uncertaintyAssignedAt
        model.backgroundSignal model.uncertainty model.regime
  | .robustnessCalculation => model.RobustnessCalculation
  | .checksApplied =>
      model.checksAppliedAt
        model.checkSuite model.instrument model.observation model.regime
  | .stableAcrossChecks =>
      model.residualStableAcrossChecksAt
        model.backgroundSignal model.checkSuite model.uncertainty model.regime
  | .selectedContaminantsInsufficient =>
      model.selectedContaminantsInsufficientAt
        model.contaminants model.backgroundSignal model.uncertainty model.regime
  | .detectionInterpretationCalculation =>
      model.DetectionInterpretationCalculation
  | .detectionInterpretationAdmissible =>
      model.detectionInterpretationAdmissibleAt
        model.backgroundSignal model.observation model.regime
  | .detectionBridgeCalculation => model.DetectionBridgeCalculation
  | .backgroundDetected => model.BackgroundDetected
  | .routeApplicable => context.RouteApplicableAt model
  | .establishedBackgroundDetection =>
      context.EstablishedCalibratedResidualBackgroundDetectionAt model
  | .nonvacuousCalibratedResidualBackgroundDetection =>
      model.NonvacuousCalibratedResidualBackgroundDetectionAt

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : CalibratedResidualBackgroundInterpretation
      Theory World Description Instrument Observation Reference RawSignal
        Background Contaminants CheckSuite Uncertainty Regime) :
    TheoryModelContext
      (CalibratedResidualBackgroundWorld
        World Description Instrument Observation Reference RawSignal
          Background Contaminants CheckSuite Uncertainty Regime)
      (CalibratedResidualBackgroundTheory
        Theory Description Instrument Observation Reference RawSignal
          Background Contaminants CheckSuite Uncertainty Regime)
      (CalibratedResidualBackgroundModel
        Description Instrument Observation Reference RawSignal Background
          Contaminants CheckSuite Uncertainty Regime)
      CalibratedResidualBackgroundClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.SelectedCalibratedResidualBackgroundSetupAt model ∧
        interpretation.theoryUsesCalibratedResidualBackgroundModel
          theoryUse.theory model
  represents model representedWorld _ :=
    representedWorld.model = model ∧
      context.SelectedCalibratedResidualBackgroundSetupAt model ∧
        interpretation.calibratedResidualBackgroundModelRepresentsWorld
          model representedWorld.world
  modelEntails model claim _ := context.ClaimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesCalibratedResidualBackgroundModel
        theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.calibratedResidualBackgroundModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : CalibratedResidualBackgroundInterpretation
      Theory World Description Instrument Observation Reference RawSignal
        Background Contaminants CheckSuite Uncertainty Regime)
    (theory : Theory) (world : World)
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) : Prop :=
  let theoryUse := calibratedResidualBackgroundTheoryAt theory model
  let representedWorld := calibratedResidualBackgroundWorldAt world model
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory model theoryUse ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound model representedWorld ())

def TheoryModelGroundedCalibratedResidualBackgroundDetectionAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : CalibratedResidualBackgroundInterpretation
      Theory World Description Instrument Observation Reference RawSignal
        Background Contaminants CheckSuite Uncertainty Regime)
    (theory : Theory) (world : World)
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime) : Prop :=
  context.EstablishedCalibratedResidualBackgroundDetectionAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem inputs_make_route_applicable
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (selected : context.SelectedCalibratedResidualBackgroundSemanticsAt model)
    (setup : model.SelectedSetup)
    (calibration : model.CalibrationCalculation)
    (separation : model.ComponentSeparationCalculation)
    (uncertainty : model.UncertaintyCalculation)
    (robustness : model.RobustnessCalculation)
    (interpretation : model.DetectionInterpretationCalculation)
    (bridge : model.DetectionBridgeCalculation) :
    context.RouteApplicableAt model :=
  ⟨selected, setup, calibration, separation, uncertainty, robustness,
    interpretation, bridge⟩

/-- The selected route produces every exact observational output in order. -/
theorem technical_route_establishes_selected_detection_outputs
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (route : model.TechnicalRouteApplicable) :
    model.calibrationCalculatedAt
        model.instrument model.calibrationReference model.rawSignal
          model.uncertainty model.regime ∧
      model.backgroundSeparatedAt
          model.rawSignal model.contaminants model.backgroundSignal
            model.regime ∧
        model.uncertaintyAssignedAt
            model.backgroundSignal model.uncertainty model.regime ∧
          model.checksAppliedAt
              model.checkSuite model.instrument model.observation model.regime ∧
            model.residualStableAcrossChecksAt
                model.backgroundSignal model.checkSuite model.uncertainty
                  model.regime ∧
              model.selectedContaminantsInsufficientAt
                  model.contaminants model.backgroundSignal model.uncertainty
                    model.regime ∧
                model.detectionInterpretationAdmissibleAt
                    model.backgroundSignal model.observation model.regime ∧
                  model.BackgroundDetected := by
  rcases route with
    ⟨setup, calibrationCalculation, separationCalculation,
      uncertaintyCalculation, robustnessCalculation,
      interpretationCalculation, detectionBridge⟩
  have calibrated := calibrationCalculation setup
  have separated := separationCalculation setup calibrated
  have uncertainty := uncertaintyCalculation setup separated
  rcases robustnessCalculation setup separated uncertainty with
    ⟨checks, stable, contaminantsInsufficient⟩
  have admissible :=
    interpretationCalculation separated uncertainty stable
      contaminantsInsufficient
  exact
    ⟨calibrated, separated, uncertainty, checks, stable,
      contaminantsInsufficient, admissible, detectionBridge admissible⟩

theorem technical_route_establishes_background_detection
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (route : model.TechnicalRouteApplicable) :
    model.BackgroundDetected :=
  (technical_route_establishes_selected_detection_outputs route).2.2.2.2.2.2.2

theorem applicable_route_establishes_background_detection
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (applicable : context.RouteApplicableAt model) :
    context.EstablishedCalibratedResidualBackgroundDetectionAt model := by
  have outputs :=
    technical_route_establishes_selected_detection_outputs applicable.2
  exact
    ⟨applicable.1, applicable.2.1, outputs.1, outputs.2.1, outputs.2.2.1,
      outputs.2.2.2.1, outputs.2.2.2.2.1, outputs.2.2.2.2.2.1,
      outputs.2.2.2.2.2.2.1, outputs.2.2.2.2.2.2.2⟩

/-- The completed route directly exhibits the selected detected background. -/
theorem applicable_route_exhibits_calibrated_residual_background_phenomenon
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (applicable : context.RouteApplicableAt model) :
    model.NonvacuousCalibratedResidualBackgroundDetectionAt := by
  have outputs :=
    technical_route_establishes_selected_detection_outputs applicable.2
  exact
    ⟨applicable.2.1, outputs.1, outputs.2.1, outputs.2.2.1,
      outputs.2.2.2.1, outputs.2.2.2.2.1, outputs.2.2.2.2.2.1,
      outputs.2.2.2.2.2.2.1, outputs.2.2.2.2.2.2.2⟩

/-- The complete calibrated-detection route realizes ordinary explanation. -/
theorem
    applicable_route_realizes_structural_calibrated_residual_background_explanation
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (applicable : context.RouteApplicableAt model) :
    context.DirectStructuralCalibratedResidualBackgroundExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedCalibratedResidualBackgroundConstraint
      model.selectedCalibratedResidualBackgroundPhenomenon ()
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with ⟨rfl, _constraint, _scope, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_calibrated_residual_background_phenomenon
            candidateRoute⟩

/-!
A realized paper-local evidence route and the complete shared technical route
explain the detection without consuming an established endpoint or ordinary
explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_calibrated_residual_background_explanation
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.RouteApplicableAt model) :
    context.DirectSourceStructuralCalibratedResidualBackgroundExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedCalibratedResidualBackgroundDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedCalibratedResidualBackgroundPhenomenon ()
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _scope, _source, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_calibrated_residual_background_phenomenon
            candidateRoute⟩

/-- A source-sensitive detection explanation exposes its evidence route. -/
theorem
    source_structural_calibrated_residual_background_explanation_exposes_derivation
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralCalibratedResidualBackgroundExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/-- Every source-sensitive detection explanation entails the ordinary one. -/
theorem
    source_structural_calibrated_residual_background_explanation_entails_ordinary_explanation
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralCalibratedResidualBackgroundExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralCalibratedResidualBackgroundExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_calibrated_residual_background_explanation
        satisfied.2.2.2.2

/--
Once the selected route has consumed its implication-valued calculations,
the exact result projects to the complete model-native detection statement.
-/
theorem
    established_detection_exhibits_nonvacuous_calibrated_residual_background_detection
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (established :
      context.EstablishedCalibratedResidualBackgroundDetectionAt model) :
    model.NonvacuousCalibratedResidualBackgroundDetectionAt :=
  established.2

theorem established_detection_exposes_selected_semantics
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (established :
      context.EstablishedCalibratedResidualBackgroundDetectionAt model) :
    context.SelectedCalibratedResidualBackgroundSemanticsAt model :=
  established.1

theorem established_detection_exposes_complete_route
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (established :
      context.EstablishedCalibratedResidualBackgroundDetectionAt model) :
    context.RouteApplicableAt model := by
  rcases established with
    ⟨selected, setup, calibrated, separated, assigned, checks, stable,
      contaminantsInsufficient, admissible, detected⟩
  exact
    ⟨selected, setup,
      (fun _setup => calibrated),
      (fun _setup _calibrated => separated),
      (fun _setup _separated => assigned),
      (fun _setup _separated _assigned =>
        ⟨checks, stable, contaminantsInsufficient⟩),
      (fun _separated _assigned _stable _insufficient => admissible),
      (fun _admissible => detected)⟩

theorem established_background_detection_realizes_controlled_experimental_detection
    (model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime)
    (established :
      context.EstablishedCalibratedResidualBackgroundDetectionAt model) :
    model.toExperimentalInferenceContext.EstablishedControlledDetectionAt
      model.selectedExperimentalAlternative model.selectedExperimentalRun
        model.calibrationReference model.rawSignal model.backgroundSignal
          model.backgroundSignal model.regime :=
  model.technical_route_realizes_controlled_experimental_detection
    (context.established_detection_exposes_complete_route established).2

theorem established_detection_exposes_selected_setup
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (established :
      context.EstablishedCalibratedResidualBackgroundDetectionAt model) :
    model.SelectedSetup :=
  established.2.1

theorem established_detection_exposes_calibration_calculation
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (established :
      context.EstablishedCalibratedResidualBackgroundDetectionAt model) :
    model.CalibrationCalculation :=
  (context.established_detection_exposes_complete_route established).2.2.1

theorem established_detection_exposes_calibrated_signal
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (established :
      context.EstablishedCalibratedResidualBackgroundDetectionAt model) :
    model.calibrationCalculatedAt
      model.instrument model.calibrationReference model.rawSignal
        model.uncertainty model.regime :=
  established.2.2.1

theorem established_detection_exposes_component_separation_calculation
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (established :
      context.EstablishedCalibratedResidualBackgroundDetectionAt model) :
    model.ComponentSeparationCalculation :=
  (context.established_detection_exposes_complete_route established).2.2.2.1

theorem established_detection_exposes_separated_background
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (established :
      context.EstablishedCalibratedResidualBackgroundDetectionAt model) :
    model.backgroundSeparatedAt
      model.rawSignal model.contaminants model.backgroundSignal model.regime :=
  established.2.2.2.1

theorem established_detection_exposes_uncertainty_calculation
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (established :
      context.EstablishedCalibratedResidualBackgroundDetectionAt model) :
    model.UncertaintyCalculation :=
  (context.established_detection_exposes_complete_route established).2.2.2.2.1

theorem established_detection_exposes_assigned_uncertainty
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (established :
      context.EstablishedCalibratedResidualBackgroundDetectionAt model) :
    model.uncertaintyAssignedAt
      model.backgroundSignal model.uncertainty model.regime :=
  established.2.2.2.2.1

theorem established_detection_exposes_robustness_calculation
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (established :
      context.EstablishedCalibratedResidualBackgroundDetectionAt model) :
    model.RobustnessCalculation :=
  (context.established_detection_exposes_complete_route established).2.2.2.2.2.1

theorem established_detection_exposes_applied_checks
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (established :
      context.EstablishedCalibratedResidualBackgroundDetectionAt model) :
    model.checksAppliedAt
      model.checkSuite model.instrument model.observation model.regime :=
  established.2.2.2.2.2.1

theorem established_detection_exposes_stable_residual
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (established :
      context.EstablishedCalibratedResidualBackgroundDetectionAt model) :
    model.residualStableAcrossChecksAt
      model.backgroundSignal model.checkSuite model.uncertainty model.regime :=
  established.2.2.2.2.2.2.1

theorem established_detection_exposes_contaminant_insufficiency
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (established :
      context.EstablishedCalibratedResidualBackgroundDetectionAt model) :
    model.selectedContaminantsInsufficientAt
      model.contaminants model.backgroundSignal model.uncertainty model.regime :=
  established.2.2.2.2.2.2.2.1

theorem established_detection_exposes_interpretation_calculation
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (established :
      context.EstablishedCalibratedResidualBackgroundDetectionAt model) :
    model.DetectionInterpretationCalculation :=
  (context.established_detection_exposes_complete_route established).2.2.2.2.2.2.1

theorem established_detection_exposes_admissible_interpretation
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (established :
      context.EstablishedCalibratedResidualBackgroundDetectionAt model) :
    model.detectionInterpretationAdmissibleAt
      model.backgroundSignal model.observation model.regime :=
  established.2.2.2.2.2.2.2.2.1

theorem established_detection_exposes_detection_bridge
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (established :
      context.EstablishedCalibratedResidualBackgroundDetectionAt model) :
    model.DetectionBridgeCalculation :=
  (context.established_detection_exposes_complete_route established).2.2.2.2.2.2.2

theorem established_detection_exposes_background_detection
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (established :
      context.EstablishedCalibratedResidualBackgroundDetectionAt model) :
    model.BackgroundDetected :=
  established.2.2.2.2.2.2.2.2.2

theorem established_detection_realizes_every_shared_claim
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (established :
      context.EstablishedCalibratedResidualBackgroundDetectionAt model) :
    ∀ claim, context.ClaimHoldsAt model claim := by
  have route :=
    context.established_detection_exposes_complete_route established
  intro claim
  cases claim with
  | selectedCalibratedResidualBackgroundSemantics => exact established.1
  | selectedSetup => exact established.2.1
  | calibrationCalculation => exact route.2.2.1
  | calibratedSignal => exact established.2.2.1
  | componentSeparationCalculation => exact route.2.2.2.1
  | separatedBackground => exact established.2.2.2.1
  | uncertaintyCalculation => exact route.2.2.2.2.1
  | assignedUncertainty => exact established.2.2.2.2.1
  | robustnessCalculation => exact route.2.2.2.2.2.1
  | checksApplied => exact established.2.2.2.2.2.1
  | stableAcrossChecks => exact established.2.2.2.2.2.2.1
  | selectedContaminantsInsufficient =>
      exact established.2.2.2.2.2.2.2.1
  | detectionInterpretationCalculation =>
      exact route.2.2.2.2.2.2.1
  | detectionInterpretationAdmissible =>
      exact established.2.2.2.2.2.2.2.2.1
  | detectionBridgeCalculation => exact route.2.2.2.2.2.2.2
  | backgroundDetected => exact established.2.2.2.2.2.2.2.2.2
  | routeApplicable => exact route
  | establishedBackgroundDetection => exact established
  | nonvacuousCalibratedResidualBackgroundDetection => exact established.2

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : CalibratedResidualBackgroundInterpretation
      Theory World Description Instrument Observation Reference RawSignal
        Background Contaminants CheckSuite Uncertainty Regime)
    {theory : Theory} {world : World}
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (selectedSetup :
      context.SelectedCalibratedResidualBackgroundSetupAt model)
    (theoryUse :
      interpretation.theoryUsesCalibratedResidualBackgroundModel theory model)
    (worldRepresentation :
      interpretation.calibratedResidualBackgroundModelRepresentsWorld
        model world)
    (theoryTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (calibratedResidualBackgroundTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (calibratedResidualBackgroundWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUse⟩
    · intro claim modelClaim
      exact ⟨theoryUse, theoryTransfer claim modelClaim⟩
  · constructor
    · exact ⟨rfl, selectedSetup, worldRepresentation⟩
    · intro claim modelClaim
      exact ⟨worldRepresentation, worldTransfer claim modelClaim⟩

theorem theory_model_grounding_exposes_selected_background_setup
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation : CalibratedResidualBackgroundInterpretation
      Theory World Description Instrument Observation Reference RawSignal
        Background Contaminants CheckSuite Uncertainty Regime}
    {theory : Theory} {world : World}
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedCalibratedResidualBackgroundSetupAt model :=
  grounding.1.1.2.1

theorem established_and_grounding_establish_grounded_detection
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : CalibratedResidualBackgroundInterpretation
      Theory World Description Instrument Observation Reference RawSignal
        Background Contaminants CheckSuite Uncertainty Regime)
    {theory : Theory} {world : World}
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (established :
      context.EstablishedCalibratedResidualBackgroundDetectionAt model)
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.TheoryModelGroundedCalibratedResidualBackgroundDetectionAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_detection_exposes_complete_technical_route
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : CalibratedResidualBackgroundInterpretation
      Theory World Description Instrument Observation Reference RawSignal
        Background Contaminants CheckSuite Uncertainty Regime)
    {theory : Theory} {world : World}
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (grounded :
      context.TheoryModelGroundedCalibratedResidualBackgroundDetectionAt
        interpretation theory world model) :
    context.RouteApplicableAt model :=
  context.established_detection_exposes_complete_route grounded.1

theorem grounded_detection_exposes_theory_and_world_bridges
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : CalibratedResidualBackgroundInterpretation
      Theory World Description Instrument Observation Reference RawSignal
        Background Contaminants CheckSuite Uncertainty Regime)
    {theory : Theory} {world : World}
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (grounded :
      context.TheoryModelGroundedCalibratedResidualBackgroundDetectionAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_detection_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : CalibratedResidualBackgroundInterpretation
      Theory World Description Instrument Observation Reference RawSignal
        Background Contaminants CheckSuite Uncertainty Regime)
    {theory : Theory} {world : World}
    {model : CalibratedResidualBackgroundModel
      Description Instrument Observation Reference RawSignal Background
        Contaminants CheckSuite Uncertainty Regime}
    (grounded :
      context.TheoryModelGroundedCalibratedResidualBackgroundDetectionAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (calibratedResidualBackgroundTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (calibratedResidualBackgroundWorldAt world model) claim () := by
  intro claim
  have modelClaim :=
    context.established_detection_realizes_every_shared_claim
      grounded.1 claim
  exact
    ⟨grounded.2.1.2 claim modelClaim,
      grounded.2.2.2 claim modelClaim⟩

namespace Countermodels

def calibrationOnlyContext :
    CalibratedResidualBackgroundContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedInstrument := ()
  selectedObservation := ()
  selectedCalibrationReference := ()
  selectedRawSignal := ()
  selectedBackgroundSignal := ()
  selectedContaminants := ()
  selectedCheckSuite := ()
  selectedUncertainty := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  instrumentObservesAt := fun _ _ _ => True
  calibrationReferenceUsedAt := fun _ _ _ => True
  rawSignalRecordedAt := fun _ _ _ => True
  contaminantsSelectedAt := fun _ _ _ => True
  checkSuiteSelectedAt := fun _ _ _ => True
  calibrationCalculatedAt := fun _ _ _ _ _ => True
  backgroundSeparatedAt := fun _ _ _ _ => False
  uncertaintyAssignedAt := fun _ _ _ => True
  checksAppliedAt := fun _ _ _ _ => True
  residualStableAcrossChecksAt := fun _ _ _ _ => True
  selectedContaminantsInsufficientAt := fun _ _ _ _ => True
  detectionInterpretationAdmissibleAt := fun _ _ _ => True
  backgroundDetectedAt := fun _ _ => True

def calibrationOnlyModel :=
  calibrationOnlyContext.selectedModel

theorem calibration_does_not_supply_component_separation :
    calibrationOnlyContext.SelectedCalibratedResidualBackgroundSemanticsAt
        calibrationOnlyModel ∧
      calibrationOnlyModel.SelectedSetup ∧
      calibrationOnlyModel.CalibrationCalculation ∧
      ¬calibrationOnlyModel.ComponentSeparationCalculation := by
  simp [calibrationOnlyModel, calibrationOnlyContext, selectedModel, modelAt,
    SelectedCalibratedResidualBackgroundSemanticsAt,
    CalibratedResidualBackgroundModel.SelectedSetup,
    CalibratedResidualBackgroundModel.CalibrationCalculation,
    CalibratedResidualBackgroundModel.ComponentSeparationCalculation]

def separatedWithoutUncertaintyContext :
    CalibratedResidualBackgroundContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedInstrument := ()
  selectedObservation := ()
  selectedCalibrationReference := ()
  selectedRawSignal := ()
  selectedBackgroundSignal := ()
  selectedContaminants := ()
  selectedCheckSuite := ()
  selectedUncertainty := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  instrumentObservesAt := fun _ _ _ => True
  calibrationReferenceUsedAt := fun _ _ _ => True
  rawSignalRecordedAt := fun _ _ _ => True
  contaminantsSelectedAt := fun _ _ _ => True
  checkSuiteSelectedAt := fun _ _ _ => True
  calibrationCalculatedAt := fun _ _ _ _ _ => True
  backgroundSeparatedAt := fun _ _ _ _ => True
  uncertaintyAssignedAt := fun _ _ _ => False
  checksAppliedAt := fun _ _ _ _ => True
  residualStableAcrossChecksAt := fun _ _ _ _ => True
  selectedContaminantsInsufficientAt := fun _ _ _ _ => True
  detectionInterpretationAdmissibleAt := fun _ _ _ => True
  backgroundDetectedAt := fun _ _ => True

def separatedWithoutUncertaintyModel :=
  separatedWithoutUncertaintyContext.selectedModel

theorem separated_background_does_not_supply_uncertainty_assignment :
    (separatedWithoutUncertaintyContext
        |>.SelectedCalibratedResidualBackgroundSemanticsAt
          separatedWithoutUncertaintyModel) ∧
      separatedWithoutUncertaintyModel.SelectedSetup ∧
        separatedWithoutUncertaintyModel.CalibrationCalculation ∧
          separatedWithoutUncertaintyModel.ComponentSeparationCalculation ∧
            separatedWithoutUncertaintyModel.calibrationCalculatedAt
                separatedWithoutUncertaintyModel.instrument
                separatedWithoutUncertaintyModel.calibrationReference
                separatedWithoutUncertaintyModel.rawSignal
                separatedWithoutUncertaintyModel.uncertainty
                separatedWithoutUncertaintyModel.regime ∧
              separatedWithoutUncertaintyModel.backgroundSeparatedAt
                  separatedWithoutUncertaintyModel.rawSignal
                  separatedWithoutUncertaintyModel.contaminants
                  separatedWithoutUncertaintyModel.backgroundSignal
                  separatedWithoutUncertaintyModel.regime ∧
                ¬separatedWithoutUncertaintyModel.UncertaintyCalculation ∧
                  ¬separatedWithoutUncertaintyContext.RouteApplicableAt
                      separatedWithoutUncertaintyModel ∧
                    ¬(separatedWithoutUncertaintyContext
                      |>.EstablishedCalibratedResidualBackgroundDetectionAt
                        separatedWithoutUncertaintyModel) := by
  simp [separatedWithoutUncertaintyModel,
    separatedWithoutUncertaintyContext, selectedModel, modelAt,
    SelectedCalibratedResidualBackgroundSemanticsAt,
    CalibratedResidualBackgroundModel.SelectedSetup,
    CalibratedResidualBackgroundModel.CalibrationCalculation,
    CalibratedResidualBackgroundModel.ComponentSeparationCalculation,
    CalibratedResidualBackgroundModel.UncertaintyCalculation,
    RouteApplicableAt,
    CalibratedResidualBackgroundModel.TechnicalRouteApplicable,
    CalibratedResidualBackgroundModel.NonvacuousCalibratedResidualBackgroundDetectionAt,
    EstablishedCalibratedResidualBackgroundDetectionAt]

def separatedWithoutRobustnessContext :
    CalibratedResidualBackgroundContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedInstrument := ()
  selectedObservation := ()
  selectedCalibrationReference := ()
  selectedRawSignal := ()
  selectedBackgroundSignal := ()
  selectedContaminants := ()
  selectedCheckSuite := ()
  selectedUncertainty := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  instrumentObservesAt := fun _ _ _ => True
  calibrationReferenceUsedAt := fun _ _ _ => True
  rawSignalRecordedAt := fun _ _ _ => True
  contaminantsSelectedAt := fun _ _ _ => True
  checkSuiteSelectedAt := fun _ _ _ => True
  calibrationCalculatedAt := fun _ _ _ _ _ => True
  backgroundSeparatedAt := fun _ _ _ _ => True
  uncertaintyAssignedAt := fun _ _ _ => True
  checksAppliedAt := fun _ _ _ _ => True
  residualStableAcrossChecksAt := fun _ _ _ _ => False
  selectedContaminantsInsufficientAt := fun _ _ _ _ => False
  detectionInterpretationAdmissibleAt := fun _ _ _ => False
  backgroundDetectedAt := fun _ _ => False

def separatedWithoutRobustnessModel :=
  separatedWithoutRobustnessContext.selectedModel

theorem separation_and_uncertainty_do_not_supply_robust_detection :
    separatedWithoutRobustnessModel.SelectedSetup ∧
      separatedWithoutRobustnessModel.CalibrationCalculation ∧
      separatedWithoutRobustnessModel.ComponentSeparationCalculation ∧
      separatedWithoutRobustnessModel.UncertaintyCalculation ∧
      ¬separatedWithoutRobustnessModel.RobustnessCalculation ∧
      ¬separatedWithoutRobustnessModel.BackgroundDetected ∧
      ¬separatedWithoutRobustnessContext.RouteApplicableAt
          separatedWithoutRobustnessModel ∧
      ¬(separatedWithoutRobustnessContext
        |>.EstablishedCalibratedResidualBackgroundDetectionAt
          separatedWithoutRobustnessModel) := by
  simp [separatedWithoutRobustnessModel,
    separatedWithoutRobustnessContext, selectedModel, modelAt,
    CalibratedResidualBackgroundModel.SelectedSetup,
    CalibratedResidualBackgroundModel.CalibrationCalculation,
    CalibratedResidualBackgroundModel.ComponentSeparationCalculation,
    CalibratedResidualBackgroundModel.UncertaintyCalculation,
    CalibratedResidualBackgroundModel.RobustnessCalculation,
    CalibratedResidualBackgroundModel.BackgroundDetected, RouteApplicableAt,
    CalibratedResidualBackgroundModel.TechnicalRouteApplicable,
    CalibratedResidualBackgroundModel.NonvacuousCalibratedResidualBackgroundDetectionAt,
    EstablishedCalibratedResidualBackgroundDetectionAt]

def robustWithoutInterpretationContext :
    CalibratedResidualBackgroundContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedInstrument := ()
  selectedObservation := ()
  selectedCalibrationReference := ()
  selectedRawSignal := ()
  selectedBackgroundSignal := ()
  selectedContaminants := ()
  selectedCheckSuite := ()
  selectedUncertainty := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  instrumentObservesAt := fun _ _ _ => True
  calibrationReferenceUsedAt := fun _ _ _ => True
  rawSignalRecordedAt := fun _ _ _ => True
  contaminantsSelectedAt := fun _ _ _ => True
  checkSuiteSelectedAt := fun _ _ _ => True
  calibrationCalculatedAt := fun _ _ _ _ _ => True
  backgroundSeparatedAt := fun _ _ _ _ => True
  uncertaintyAssignedAt := fun _ _ _ => True
  checksAppliedAt := fun _ _ _ _ => True
  residualStableAcrossChecksAt := fun _ _ _ _ => True
  selectedContaminantsInsufficientAt := fun _ _ _ _ => True
  detectionInterpretationAdmissibleAt := fun _ _ _ => False
  backgroundDetectedAt := fun _ _ => True

def robustWithoutInterpretationModel :=
  robustWithoutInterpretationContext.selectedModel

theorem robust_residual_evidence_does_not_supply_detection_interpretation :
    robustWithoutInterpretationModel.SelectedSetup ∧
      robustWithoutInterpretationModel.CalibrationCalculation ∧
        robustWithoutInterpretationModel.ComponentSeparationCalculation ∧
          robustWithoutInterpretationModel.UncertaintyCalculation ∧
            robustWithoutInterpretationModel.RobustnessCalculation ∧
              robustWithoutInterpretationModel.checksAppliedAt
                  robustWithoutInterpretationModel.checkSuite
                  robustWithoutInterpretationModel.instrument
                  robustWithoutInterpretationModel.observation
                  robustWithoutInterpretationModel.regime ∧
                robustWithoutInterpretationModel.residualStableAcrossChecksAt
                    robustWithoutInterpretationModel.backgroundSignal
                    robustWithoutInterpretationModel.checkSuite
                    robustWithoutInterpretationModel.uncertainty
                    robustWithoutInterpretationModel.regime ∧
                  robustWithoutInterpretationModel.selectedContaminantsInsufficientAt
                    robustWithoutInterpretationModel.contaminants
                    robustWithoutInterpretationModel.backgroundSignal
                    robustWithoutInterpretationModel.uncertainty
                    robustWithoutInterpretationModel.regime ∧
                    ¬robustWithoutInterpretationModel.DetectionInterpretationCalculation ∧
                      robustWithoutInterpretationModel.BackgroundDetected ∧
                        ¬robustWithoutInterpretationContext.RouteApplicableAt
                            robustWithoutInterpretationModel ∧
                          ¬(robustWithoutInterpretationContext
                            |>.EstablishedCalibratedResidualBackgroundDetectionAt
                              robustWithoutInterpretationModel) := by
  simp [robustWithoutInterpretationModel,
    robustWithoutInterpretationContext, selectedModel, modelAt,
    CalibratedResidualBackgroundModel.SelectedSetup,
    CalibratedResidualBackgroundModel.CalibrationCalculation,
    CalibratedResidualBackgroundModel.ComponentSeparationCalculation,
    CalibratedResidualBackgroundModel.UncertaintyCalculation,
    CalibratedResidualBackgroundModel.RobustnessCalculation,
    CalibratedResidualBackgroundModel.DetectionInterpretationCalculation,
    CalibratedResidualBackgroundModel.BackgroundDetected, RouteApplicableAt,
    CalibratedResidualBackgroundModel.TechnicalRouteApplicable,
    CalibratedResidualBackgroundModel.NonvacuousCalibratedResidualBackgroundDetectionAt,
    EstablishedCalibratedResidualBackgroundDetectionAt]

def robustWithoutBridgeContext :
    CalibratedResidualBackgroundContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedInstrument := ()
  selectedObservation := ()
  selectedCalibrationReference := ()
  selectedRawSignal := ()
  selectedBackgroundSignal := ()
  selectedContaminants := ()
  selectedCheckSuite := ()
  selectedUncertainty := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  instrumentObservesAt := fun _ _ _ => True
  calibrationReferenceUsedAt := fun _ _ _ => True
  rawSignalRecordedAt := fun _ _ _ => True
  contaminantsSelectedAt := fun _ _ _ => True
  checkSuiteSelectedAt := fun _ _ _ => True
  calibrationCalculatedAt := fun _ _ _ _ _ => True
  backgroundSeparatedAt := fun _ _ _ _ => True
  uncertaintyAssignedAt := fun _ _ _ => True
  checksAppliedAt := fun _ _ _ _ => True
  residualStableAcrossChecksAt := fun _ _ _ _ => True
  selectedContaminantsInsufficientAt := fun _ _ _ _ => True
  detectionInterpretationAdmissibleAt := fun _ _ _ => True
  backgroundDetectedAt := fun _ _ => False

def robustWithoutBridgeModel :=
  robustWithoutBridgeContext.selectedModel

theorem robust_residual_evidence_does_not_supply_detection_bridge :
    robustWithoutBridgeModel.SelectedSetup ∧
      robustWithoutBridgeModel.CalibrationCalculation ∧
      robustWithoutBridgeModel.ComponentSeparationCalculation ∧
      robustWithoutBridgeModel.UncertaintyCalculation ∧
      robustWithoutBridgeModel.RobustnessCalculation ∧
      robustWithoutBridgeModel.DetectionInterpretationCalculation ∧
      robustWithoutBridgeModel.detectionInterpretationAdmissibleAt
          robustWithoutBridgeModel.backgroundSignal
          robustWithoutBridgeModel.observation
          robustWithoutBridgeModel.regime ∧
        ¬robustWithoutBridgeModel.DetectionBridgeCalculation ∧
          ¬robustWithoutBridgeModel.BackgroundDetected ∧
            ¬robustWithoutBridgeContext.RouteApplicableAt
                robustWithoutBridgeModel ∧
              ¬(robustWithoutBridgeContext
                |>.EstablishedCalibratedResidualBackgroundDetectionAt
                  robustWithoutBridgeModel) := by
  simp [robustWithoutBridgeModel, robustWithoutBridgeContext, selectedModel,
    modelAt,
    CalibratedResidualBackgroundModel.SelectedSetup,
    CalibratedResidualBackgroundModel.CalibrationCalculation,
    CalibratedResidualBackgroundModel.ComponentSeparationCalculation,
    CalibratedResidualBackgroundModel.UncertaintyCalculation,
    CalibratedResidualBackgroundModel.RobustnessCalculation,
    CalibratedResidualBackgroundModel.DetectionInterpretationCalculation,
    CalibratedResidualBackgroundModel.DetectionBridgeCalculation,
    CalibratedResidualBackgroundModel.BackgroundDetected, RouteApplicableAt,
    CalibratedResidualBackgroundModel.TechnicalRouteApplicable,
    CalibratedResidualBackgroundModel.NonvacuousCalibratedResidualBackgroundDetectionAt,
    EstablishedCalibratedResidualBackgroundDetectionAt]

def completedContext :
    CalibratedResidualBackgroundContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedInstrument := ()
  selectedObservation := ()
  selectedCalibrationReference := ()
  selectedRawSignal := ()
  selectedBackgroundSignal := ()
  selectedContaminants := ()
  selectedCheckSuite := ()
  selectedUncertainty := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  instrumentObservesAt := fun _ _ _ => True
  calibrationReferenceUsedAt := fun _ _ _ => True
  rawSignalRecordedAt := fun _ _ _ => True
  contaminantsSelectedAt := fun _ _ _ => True
  checkSuiteSelectedAt := fun _ _ _ => True
  calibrationCalculatedAt := fun _ _ _ _ _ => True
  backgroundSeparatedAt := fun _ _ _ _ => True
  uncertaintyAssignedAt := fun _ _ _ => True
  checksAppliedAt := fun _ _ _ _ => True
  residualStableAcrossChecksAt := fun _ _ _ _ => True
  selectedContaminantsInsufficientAt := fun _ _ _ _ => True
  detectionInterpretationAdmissibleAt := fun _ _ _ => True
  backgroundDetectedAt := fun _ _ => True

def completedModel :=
  completedContext.selectedModel

def completedDetection :
    completedContext.EstablishedCalibratedResidualBackgroundDetectionAt
      completedModel := by
  apply completedContext.applicable_route_establishes_background_detection
  refine ⟨rfl, ?_⟩
  simp [completedModel, completedContext, selectedModel, modelAt,
    CalibratedResidualBackgroundModel.TechnicalRouteApplicable,
    CalibratedResidualBackgroundModel.SelectedSetup,
    CalibratedResidualBackgroundModel.CalibrationCalculation,
    CalibratedResidualBackgroundModel.ComponentSeparationCalculation,
    CalibratedResidualBackgroundModel.UncertaintyCalculation,
    CalibratedResidualBackgroundModel.RobustnessCalculation,
    CalibratedResidualBackgroundModel.DetectionInterpretationCalculation,
    CalibratedResidualBackgroundModel.DetectionBridgeCalculation]

theorem
    completed_detection_exhibits_nonvacuous_calibrated_residual_background_detection :
    completedModel.NonvacuousCalibratedResidualBackgroundDetectionAt :=
  completedContext
    |>.established_detection_exhibits_nonvacuous_calibrated_residual_background_detection
      completedDetection

/-!
A completed calibrated detection and its ordinary explanation do not recover
which paper-local observational derivation produced the evidence.
-/
theorem
    completed_detection_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    completedContext.RouteApplicableAt completedModel ∧
      completedContext.EstablishedCalibratedResidualBackgroundDetectionAt
          completedModel ∧
        completedContext.DirectStructuralCalibratedResidualBackgroundExplanationAt
            completedModel ∧
          ¬(completedContext
            |>.DirectSourceStructuralCalibratedResidualBackgroundExplanationAt
              completedModel () (fun _ : Unit => False)) := by
  have route :=
    completedContext.established_detection_exposes_complete_route
      completedDetection
  refine
    ⟨route, completedDetection,
      completedContext
        |>.applicable_route_realizes_structural_calibrated_residual_background_explanation
          route,
      ?_⟩
  intro sourced
  exact
    completedContext
      |>.source_structural_calibrated_residual_background_explanation_exposes_derivation
        sourced

/-- Completed detection supplies no mathematical quantity assignment. -/
def noAssignedBackgroundRepresentation :
    QuantityRepresentationContext
      Unit Unit Unit Unit Unit Unit Unit Unit where
  physicallyHasValueAt := fun _ _ _ _ _ => True
  mathematicalStateAdmissibleAt := fun _ _ => True
  mathematicalQuantityAdmissibleAt := fun _ _ => True
  representsStateAt := fun _ _ _ _ => True
  representsQuantityAt := fun _ _ _ _ => True
  assignsValueAt := fun _ _ _ _ => False
  representsValueAt := fun _ _ _ _ _ => True

theorem completed_detection_does_not_supply_represented_value_assignment :
    completedContext.EstablishedCalibratedResidualBackgroundDetectionAt
        completedModel ∧
      ¬noAssignedBackgroundRepresentation.AssignedRepresentedValueAt
          () () () () () () () () ∧
        ¬((completedModel.toOperationalValueContext
            noAssignedBackgroundRepresentation)
          |>.RecordedMeasurementAssignmentAt
            () () () () () () () () ()) ∧
          ¬((completedModel.toOperationalValueContext
              noAssignedBackgroundRepresentation)
            |>.OperationallyEstablishedValueAt
              () () () () () () () () ()) := by
  have noAssignment :
      ¬noAssignedBackgroundRepresentation.AssignedRepresentedValueAt
        () () () () () () () () := by
    intro assignment
    exact assignment.2.1
  have noRecorded :
      ¬((completedModel.toOperationalValueContext
          noAssignedBackgroundRepresentation)
        |>.RecordedMeasurementAssignmentAt
          () () () () () () () () ()) := by
    intro recorded
    rcases recorded with
      ⟨procedure, apparatus, access, implementation, accessible,
        measures, performed, record, assignment⟩
    exact noAssignment assignment
  exact
    ⟨completedDetection, noAssignment, noRecorded,
      fun operational => noRecorded operational.1⟩

/--
An actual represented assignment can be recorded while its represented
physical value is false. This keeps faithfulness logically active in the
shared operational-value theorem.
-/
def assignedButUnfaithfulBackgroundRepresentation :
    QuantityRepresentationContext
      Unit Unit Unit Unit Unit Unit Unit Unit where
  physicallyHasValueAt := fun _ _ _ _ _ => False
  mathematicalStateAdmissibleAt := fun _ _ => True
  mathematicalQuantityAdmissibleAt := fun _ _ => True
  representsStateAt := fun _ _ _ _ => True
  representsQuantityAt := fun _ _ _ _ => True
  assignsValueAt := fun _ _ _ _ => True
  representsValueAt := fun _ _ _ _ _ => True

def assignedButUnfaithfulBackgroundValue :
    assignedButUnfaithfulBackgroundRepresentation.AssignedRepresentedValueAt
      () () () () () () () () :=
  ⟨⟨trivial, trivial, trivial, trivial⟩, trivial, trivial⟩

theorem
    completed_detection_and_recorded_assignment_do_not_supply_operational_value_without_faithfulness :
    completedContext.EstablishedCalibratedResidualBackgroundDetectionAt
        completedModel ∧
      ((completedModel.toOperationalValueContext
          assignedButUnfaithfulBackgroundRepresentation)
        |>.RecordedMeasurementAssignmentAt
          () () () () () () () () ()) ∧
        assignedButUnfaithfulBackgroundRepresentation.UnfaithfullyRepresentsAt
          () () () () ∧
          ¬((completedModel.toOperationalValueContext
              assignedButUnfaithfulBackgroundRepresentation)
            |>.OperationallyEstablishedValueAt
              () () () () () () () () ()) := by
  have recorded :=
    completedModel
      |>.nonvacuous_detection_realizes_selected_recorded_measurement_assignment
        assignedButUnfaithfulBackgroundRepresentation () () ()
          completed_detection_exhibits_nonvacuous_calibrated_residual_background_detection
            assignedButUnfaithfulBackgroundValue
  have unfaithful :
      assignedButUnfaithfulBackgroundRepresentation.UnfaithfullyRepresentsAt
        () () () () :=
    ⟨(), (), (), (), assignedButUnfaithfulBackgroundValue, id⟩
  have notOperational :
      ¬((completedModel.toOperationalValueContext
          assignedButUnfaithfulBackgroundRepresentation)
        |>.OperationallyEstablishedValueAt
          () () () () () () () () ()) := by
    intro operational
    exact operational.2
  exact ⟨completedDetection, recorded, unfaithful, notOperational⟩

def outputsWithoutSetupContext :
    CalibratedResidualBackgroundContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  { completedContext with validity := { validAt := fun _ _ => False } }

def outputsWithoutSetupModel :=
  outputsWithoutSetupContext.selectedModel

theorem completed_detection_outputs_without_setup_do_not_reconstruct_route :
    (outputsWithoutSetupContext
        |>.SelectedCalibratedResidualBackgroundSemanticsAt
          outputsWithoutSetupModel) ∧
      ¬outputsWithoutSetupModel.SelectedSetup ∧
        outputsWithoutSetupModel.calibrationCalculatedAt
            outputsWithoutSetupModel.instrument
            outputsWithoutSetupModel.calibrationReference
            outputsWithoutSetupModel.rawSignal
            outputsWithoutSetupModel.uncertainty
            outputsWithoutSetupModel.regime ∧
          outputsWithoutSetupModel.backgroundSeparatedAt
              outputsWithoutSetupModel.rawSignal
              outputsWithoutSetupModel.contaminants
              outputsWithoutSetupModel.backgroundSignal
              outputsWithoutSetupModel.regime ∧
            outputsWithoutSetupModel.uncertaintyAssignedAt
                outputsWithoutSetupModel.backgroundSignal
                outputsWithoutSetupModel.uncertainty
                outputsWithoutSetupModel.regime ∧
              outputsWithoutSetupModel.checksAppliedAt
                  outputsWithoutSetupModel.checkSuite
                  outputsWithoutSetupModel.instrument
                  outputsWithoutSetupModel.observation
                  outputsWithoutSetupModel.regime ∧
                outputsWithoutSetupModel.residualStableAcrossChecksAt
                    outputsWithoutSetupModel.backgroundSignal
                    outputsWithoutSetupModel.checkSuite
                    outputsWithoutSetupModel.uncertainty
                    outputsWithoutSetupModel.regime ∧
                  outputsWithoutSetupModel.selectedContaminantsInsufficientAt
                      outputsWithoutSetupModel.contaminants
                      outputsWithoutSetupModel.backgroundSignal
                      outputsWithoutSetupModel.uncertainty
                      outputsWithoutSetupModel.regime ∧
                    outputsWithoutSetupModel.detectionInterpretationAdmissibleAt
                        outputsWithoutSetupModel.backgroundSignal
                        outputsWithoutSetupModel.observation
                        outputsWithoutSetupModel.regime ∧
                      outputsWithoutSetupModel.BackgroundDetected ∧
                        ¬outputsWithoutSetupContext.RouteApplicableAt
                            outputsWithoutSetupModel ∧
                          ¬(outputsWithoutSetupContext
                            |>.EstablishedCalibratedResidualBackgroundDetectionAt
                              outputsWithoutSetupModel) := by
  simp [outputsWithoutSetupModel, outputsWithoutSetupContext,
    completedContext, selectedModel, modelAt,
    SelectedCalibratedResidualBackgroundSemanticsAt,
    CalibratedResidualBackgroundModel.SelectedSetup,
    CalibratedResidualBackgroundModel.BackgroundDetected, RouteApplicableAt,
    CalibratedResidualBackgroundModel.TechnicalRouteApplicable,
    CalibratedResidualBackgroundModel.NonvacuousCalibratedResidualBackgroundDetectionAt,
    EstablishedCalibratedResidualBackgroundDetectionAt]

/--
The analysis contracts are implication-valued. They can all hold when setup
is false, but the direct model-native detection proposition still fails
because it retains the actual observational setup.
-/
theorem
    implication_valued_detection_calculations_without_setup_are_not_directly_nonvacuous :
    outputsWithoutSetupModel.CalibrationCalculation ∧
      outputsWithoutSetupModel.ComponentSeparationCalculation ∧
        outputsWithoutSetupModel.UncertaintyCalculation ∧
          outputsWithoutSetupModel.RobustnessCalculation ∧
            outputsWithoutSetupModel.DetectionInterpretationCalculation ∧
              outputsWithoutSetupModel.DetectionBridgeCalculation ∧
                ¬outputsWithoutSetupModel.NonvacuousCalibratedResidualBackgroundDetectionAt := by
  simp [outputsWithoutSetupModel, outputsWithoutSetupContext,
    completedContext, selectedModel, modelAt,
    CalibratedResidualBackgroundModel.SelectedSetup,
    CalibratedResidualBackgroundModel.CalibrationCalculation,
    CalibratedResidualBackgroundModel.ComponentSeparationCalculation,
    CalibratedResidualBackgroundModel.UncertaintyCalculation,
    CalibratedResidualBackgroundModel.RobustnessCalculation,
    CalibratedResidualBackgroundModel.DetectionInterpretationCalculation,
    CalibratedResidualBackgroundModel.DetectionBridgeCalculation,
    CalibratedResidualBackgroundModel.NonvacuousCalibratedResidualBackgroundDetectionAt]

def allBackgroundClaimsDeclaredTrue :
    CalibratedResidualBackgroundInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesCalibratedResidualBackgroundModel := fun _ _ => True
  calibratedResidualBackgroundModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

theorem exact_selection_and_detection_outputs_without_setup_cannot_ground :
    outputsWithoutSetupContext.SelectedCalibratedResidualBackgroundSemanticsAt
        outputsWithoutSetupModel ∧
      ¬outputsWithoutSetupContext.SelectedCalibratedResidualBackgroundSetupAt
          outputsWithoutSetupModel ∧
        ¬outputsWithoutSetupContext.TheoryModelGroundingAt
          allBackgroundClaimsDeclaredTrue () () outputsWithoutSetupModel := by
  refine ⟨rfl, ?_, ?_⟩
  · intro selectedSetup
    exact selectedSetup.2.1
  · intro grounding
    exact
      (outputsWithoutSetupContext
        |>.theory_model_grounding_exposes_selected_background_setup
          grounding).2.1

def setupWithoutDetectionOutputsContext :
    CalibratedResidualBackgroundContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  { completedContext with
      calibrationCalculatedAt := fun _ _ _ _ _ => False
      backgroundSeparatedAt := fun _ _ _ _ => False
      uncertaintyAssignedAt := fun _ _ _ => False
      checksAppliedAt := fun _ _ _ _ => False
      residualStableAcrossChecksAt := fun _ _ _ _ => False
      selectedContaminantsInsufficientAt := fun _ _ _ _ => False
      detectionInterpretationAdmissibleAt := fun _ _ _ => False
      backgroundDetectedAt := fun _ _ => False }

def setupWithoutDetectionOutputsModel :=
  setupWithoutDetectionOutputsContext.selectedModel

def selectedSetupGroundingWithoutDetectionOutputs :
    setupWithoutDetectionOutputsContext.TheoryModelGroundingAt
      allBackgroundClaimsDeclaredTrue () ()
        setupWithoutDetectionOutputsModel := by
  apply
    setupWithoutDetectionOutputsContext
      |>.theory_model_inputs_establish_grounding
        allBackgroundClaimsDeclaredTrue
  · simp [SelectedCalibratedResidualBackgroundSetupAt,
      SelectedCalibratedResidualBackgroundSemanticsAt,
      setupWithoutDetectionOutputsModel,
      setupWithoutDetectionOutputsContext, completedContext, selectedModel,
      modelAt, CalibratedResidualBackgroundModel.SelectedSetup]
  · trivial
  · trivial
  · intro _claim _modelClaim
    trivial
  · intro _claim _modelClaim
    trivial

theorem selected_setup_can_ground_without_detection_outputs :
    (setupWithoutDetectionOutputsContext
      |>.SelectedCalibratedResidualBackgroundSetupAt
        setupWithoutDetectionOutputsModel) ∧
      setupWithoutDetectionOutputsContext.TheoryModelGroundingAt
          allBackgroundClaimsDeclaredTrue () ()
            setupWithoutDetectionOutputsModel ∧
        (¬(CalibratedResidualBackgroundModel.NonvacuousCalibratedResidualBackgroundDetectionAt
          setupWithoutDetectionOutputsModel)) ∧
          ¬(setupWithoutDetectionOutputsContext
            |>.EstablishedCalibratedResidualBackgroundDetectionAt
              setupWithoutDetectionOutputsModel) := by
  refine ⟨?_, selectedSetupGroundingWithoutDetectionOutputs, ?_, ?_⟩ <;>
    simp [SelectedCalibratedResidualBackgroundSetupAt,
      SelectedCalibratedResidualBackgroundSemanticsAt,
      EstablishedCalibratedResidualBackgroundDetectionAt,
      CalibratedResidualBackgroundModel.NonvacuousCalibratedResidualBackgroundDetectionAt,
      CalibratedResidualBackgroundModel.SelectedSetup,
      CalibratedResidualBackgroundModel.BackgroundDetected,
      setupWithoutDetectionOutputsModel,
      setupWithoutDetectionOutputsContext, completedContext, selectedModel,
      modelAt]

def selectedGroundingWithoutDetectionRoute :
    calibrationOnlyContext.TheoryModelGroundingAt
      allBackgroundClaimsDeclaredTrue () () calibrationOnlyModel := by
  apply
    calibrationOnlyContext
      |>.theory_model_inputs_establish_grounding
        allBackgroundClaimsDeclaredTrue
  · exact
      ⟨rfl,
        calibration_does_not_supply_component_separation.2.1⟩
  · trivial
  · trivial
  · intro _claim _modelClaim
    trivial
  · intro _claim _modelClaim
    trivial

theorem theory_model_grounding_does_not_supply_detection_route :
    calibrationOnlyContext.TheoryModelGroundingAt
        allBackgroundClaimsDeclaredTrue () () calibrationOnlyModel ∧
      ¬calibrationOnlyContext.RouteApplicableAt calibrationOnlyModel := by
  exact
    ⟨selectedGroundingWithoutDetectionRoute,
      fun route =>
        calibration_does_not_supply_component_separation.2.2.2
          route.2.2.2.1⟩

theorem theory_and_world_claims_do_not_reconstruct_detection_route :
    let semantics :=
      calibrationOnlyContext.toTheoryModelContext
        allBackgroundClaimsDeclaredTrue
    (∀ claim,
      semantics.theoryEntails
        (calibratedResidualBackgroundTheoryAt () calibrationOnlyModel)
          claim ()) ∧
      (∀ claim,
        semantics.trueIn
          (calibratedResidualBackgroundWorldAt () calibrationOnlyModel)
            claim ()) ∧
        ¬calibrationOnlyContext.RouteApplicableAt calibrationOnlyModel := by
  dsimp
  constructor
  · intro claim
    exact ⟨trivial, trivial⟩
  · constructor
    · intro claim
      exact ⟨trivial, trivial⟩
    · intro route
      exact
        calibration_does_not_supply_component_separation.2.2.2
          route.2.2.2.1

def rejectedBackgroundInterpretation :
    CalibratedResidualBackgroundInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesCalibratedResidualBackgroundModel := fun _ _ => True
  calibratedResidualBackgroundModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => True

theorem completed_detection_does_not_supply_theory_model_grounding :
    completedContext.EstablishedCalibratedResidualBackgroundDetectionAt
        completedModel ∧
      ¬completedContext.TheoryModelGroundingAt
        rejectedBackgroundInterpretation () () completedModel := by
  refine ⟨completedDetection, ?_⟩
  intro grounding
  exact
    (grounding.1.2 .selectedCalibratedResidualBackgroundSemantics
      completedDetection.1).2

def sensitivityContext :
    CalibratedResidualBackgroundContext
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedInstrument := false
  selectedObservation := false
  selectedCalibrationReference := false
  selectedRawSignal := false
  selectedBackgroundSignal := false
  selectedContaminants := false
  selectedCheckSuite := false
  selectedUncertainty := false
  selectedRegime := false
  validity := { validAt := fun _ _ => False }
  instrumentObservesAt := fun _ _ _ => False
  calibrationReferenceUsedAt := fun _ _ _ => False
  rawSignalRecordedAt := fun _ _ _ => False
  contaminantsSelectedAt := fun _ _ _ => False
  checkSuiteSelectedAt := fun _ _ _ => False
  calibrationCalculatedAt := fun _ _ _ _ _ => False
  backgroundSeparatedAt := fun _ _ _ _ => False
  uncertaintyAssignedAt := fun _ _ _ => False
  checksAppliedAt := fun _ _ _ _ => False
  residualStableAcrossChecksAt := fun _ _ _ _ => False
  selectedContaminantsInsufficientAt := fun _ _ _ _ => False
  detectionInterpretationAdmissibleAt := fun _ _ _ => False
  backgroundDetectedAt := fun _ _ => False

def sensitivityModel :
    CalibratedResidualBackgroundModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  sensitivityContext.selectedModel

/-- A finite model whose selected instrument-observation run is admissible. -/
def experimentalRunSensitivityModel :
    CalibratedResidualBackgroundModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { sensitivityModel with
      validAt := fun description regime =>
        description = false /\ regime = false
      instrumentObservesAt := fun instrument observation regime =>
        instrument = false /\ observation = false /\ regime = false }

def changedInstrumentRun :
    CalibratedResidualExperimentalRun Bool Bool :=
  ⟨true, false⟩

def changedObservationRun :
    CalibratedResidualExperimentalRun Bool Bool :=
  ⟨false, true⟩

theorem experimental_inference_adapter_retains_both_run_indices :
    (experimentalRunSensitivityModel.toExperimentalInferenceContext
        |>.experimentAdmissibleAt
          experimentalRunSensitivityModel.selectedExperimentalRun false) /\
      (¬(experimentalRunSensitivityModel.toExperimentalInferenceContext
        |>.experimentAdmissibleAt changedInstrumentRun false)) /\
      ¬(experimentalRunSensitivityModel.toExperimentalInferenceContext
        |>.experimentAdmissibleAt changedObservationRun false) := by
  simp [experimentalRunSensitivityModel, sensitivityModel, sensitivityContext,
    selectedModel, modelAt,
    CalibratedResidualBackgroundModel.selectedExperimentalRun,
    CalibratedResidualBackgroundModel.toExperimentalInferenceContext,
    changedInstrumentRun,
    changedObservationRun]

def changedDescriptionModel := { sensitivityModel with description := true }
def changedInstrumentModel := { sensitivityModel with instrument := true }
def changedObservationModel := { sensitivityModel with observation := true }
def changedReferenceModel :=
  { sensitivityModel with calibrationReference := true }
def changedRawSignalModel := { sensitivityModel with rawSignal := true }
def changedBackgroundSignalModel :=
  { sensitivityModel with backgroundSignal := true }
def changedContaminantsModel := { sensitivityModel with contaminants := true }
def changedCheckSuiteModel := { sensitivityModel with checkSuite := true }
def changedUncertaintyModel := { sensitivityModel with uncertainty := true }
def changedRegimeModel := { sensitivityModel with regime := true }

def changedValidityModel :=
  { sensitivityModel with validAt := fun _ _ => True }
def changedInstrumentObservesModel :=
  { sensitivityModel with instrumentObservesAt := fun _ _ _ => True }
def changedCalibrationReferenceUsedModel :=
  { sensitivityModel with
      calibrationReferenceUsedAt := fun _ _ _ => True }
def changedRawSignalRecordedModel :=
  { sensitivityModel with rawSignalRecordedAt := fun _ _ _ => True }
def changedContaminantsSelectedModel :=
  { sensitivityModel with contaminantsSelectedAt := fun _ _ _ => True }
def changedCheckSuiteSelectedModel :=
  { sensitivityModel with checkSuiteSelectedAt := fun _ _ _ => True }
def changedCalibrationCalculatedModel :=
  { sensitivityModel with calibrationCalculatedAt := fun _ _ _ _ _ => True }
def changedBackgroundSeparatedModel :=
  { sensitivityModel with backgroundSeparatedAt := fun _ _ _ _ => True }
def changedUncertaintyAssignedModel :=
  { sensitivityModel with uncertaintyAssignedAt := fun _ _ _ => True }
def changedChecksAppliedModel :=
  { sensitivityModel with checksAppliedAt := fun _ _ _ _ => True }
def changedResidualStableModel :=
  { sensitivityModel with
      residualStableAcrossChecksAt := fun _ _ _ _ => True }
def changedContaminantsInsufficientModel :=
  { sensitivityModel with
      selectedContaminantsInsufficientAt := fun _ _ _ _ => True }
def changedDetectionInterpretationModel :=
  { sensitivityModel with
      detectionInterpretationAdmissibleAt := fun _ _ _ => True }
def changedBackgroundDetectedModel :=
  { sensitivityModel with backgroundDetectedAt := fun _ _ => True }

/--
A route-shaped finite model used for direct activity checks. Each relation is
true only at the selected ten observational data, so this is not merely the
all-false record used by exact-equality sensitivity checks.
-/
def directSensitivityModel :
    CalibratedResidualBackgroundModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool :=
  { sensitivityModel with
      validAt := fun description regime =>
        description = false /\ regime = false
      instrumentObservesAt := fun instrument observation regime =>
        instrument = false /\ observation = false /\ regime = false
      calibrationReferenceUsedAt := fun reference instrument regime =>
        reference = false /\ instrument = false /\ regime = false
      rawSignalRecordedAt := fun observation rawSignal regime =>
        observation = false /\ rawSignal = false /\ regime = false
      contaminantsSelectedAt := fun contaminants observation regime =>
        contaminants = false /\ observation = false /\ regime = false
      checkSuiteSelectedAt := fun checkSuite observation regime =>
        checkSuite = false /\ observation = false /\ regime = false
      calibrationCalculatedAt :=
        fun instrument reference rawSignal uncertainty regime =>
          instrument = false /\ reference = false /\ rawSignal = false /\
            uncertainty = false /\ regime = false
      backgroundSeparatedAt := fun rawSignal contaminants background regime =>
        rawSignal = false /\ contaminants = false /\ background = false /\
          regime = false
      uncertaintyAssignedAt := fun background uncertainty regime =>
        background = false /\ uncertainty = false /\ regime = false
      checksAppliedAt := fun checkSuite instrument observation regime =>
        checkSuite = false /\ instrument = false /\ observation = false /\
          regime = false
      residualStableAcrossChecksAt :=
        fun background checkSuite uncertainty regime =>
          background = false /\ checkSuite = false /\ uncertainty = false /\
            regime = false
      selectedContaminantsInsufficientAt :=
        fun contaminants background uncertainty regime =>
          contaminants = false /\ background = false /\ uncertainty = false /\
            regime = false
      detectionInterpretationAdmissibleAt :=
        fun background observation regime =>
          background = false /\ observation = false /\ regime = false
      backgroundDetectedAt := fun background regime =>
        background = false /\ regime = false }

def directChangedDescriptionModel :=
  { directSensitivityModel with description := true }
def directChangedInstrumentModel :=
  { directSensitivityModel with instrument := true }
def directChangedObservationModel :=
  { directSensitivityModel with observation := true }
def directChangedReferenceModel :=
  { directSensitivityModel with calibrationReference := true }
def directChangedRawSignalModel :=
  { directSensitivityModel with rawSignal := true }
def directChangedBackgroundSignalModel :=
  { directSensitivityModel with backgroundSignal := true }
def directChangedContaminantsModel :=
  { directSensitivityModel with contaminants := true }
def directChangedCheckSuiteModel :=
  { directSensitivityModel with checkSuite := true }
def directChangedUncertaintyModel :=
  { directSensitivityModel with uncertainty := true }
def directChangedRegimeModel :=
  { directSensitivityModel with regime := true }

def directChangedValidityModel :=
  { directSensitivityModel with validAt := fun _ _ => False }
def directChangedInstrumentObservesModel :=
  { directSensitivityModel with instrumentObservesAt := fun _ _ _ => False }
def directChangedCalibrationReferenceUsedModel :=
  { directSensitivityModel with
      calibrationReferenceUsedAt := fun _ _ _ => False }
def directChangedRawSignalRecordedModel :=
  { directSensitivityModel with rawSignalRecordedAt := fun _ _ _ => False }
def directChangedContaminantsSelectedModel :=
  { directSensitivityModel with contaminantsSelectedAt := fun _ _ _ => False }
def directChangedCheckSuiteSelectedModel :=
  { directSensitivityModel with checkSuiteSelectedAt := fun _ _ _ => False }
def directChangedCalibrationCalculatedModel :=
  { directSensitivityModel with
      calibrationCalculatedAt := fun _ _ _ _ _ => False }
def directChangedBackgroundSeparatedModel :=
  { directSensitivityModel with backgroundSeparatedAt := fun _ _ _ _ => False }
def directChangedUncertaintyAssignedModel :=
  { directSensitivityModel with uncertaintyAssignedAt := fun _ _ _ => False }
def directChangedChecksAppliedModel :=
  { directSensitivityModel with checksAppliedAt := fun _ _ _ _ => False }
def directChangedResidualStableModel :=
  { directSensitivityModel with
      residualStableAcrossChecksAt := fun _ _ _ _ => False }
def directChangedContaminantsInsufficientModel :=
  { directSensitivityModel with
      selectedContaminantsInsufficientAt := fun _ _ _ _ => False }
def directChangedDetectionInterpretationModel :=
  { directSensitivityModel with
      detectionInterpretationAdmissibleAt := fun _ _ _ => False }
def directChangedBackgroundDetectedModel :=
  { directSensitivityModel with backgroundDetectedAt := fun _ _ => False }

theorem selected_background_detection_indices_are_distinct :
    sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        sensitivityModel ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedDescriptionModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedInstrumentModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedObservationModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedReferenceModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedRawSignalModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedBackgroundSignalModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedContaminantsModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedCheckSuiteModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedUncertaintyModel) ∧
      ¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    intro equal
  · unfold SelectedCalibratedResidualBackgroundSemanticsAt at equal
    have changed := congrArg (fun model => model.description) equal
    simp [changedDescriptionModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · unfold SelectedCalibratedResidualBackgroundSemanticsAt at equal
    have changed := congrArg (fun model => model.instrument) equal
    simp [changedInstrumentModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · unfold SelectedCalibratedResidualBackgroundSemanticsAt at equal
    have changed := congrArg (fun model => model.observation) equal
    simp [changedObservationModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · unfold SelectedCalibratedResidualBackgroundSemanticsAt at equal
    have changed := congrArg (fun model => model.calibrationReference) equal
    simp [changedReferenceModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · unfold SelectedCalibratedResidualBackgroundSemanticsAt at equal
    have changed := congrArg (fun model => model.rawSignal) equal
    simp [changedRawSignalModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · unfold SelectedCalibratedResidualBackgroundSemanticsAt at equal
    have changed := congrArg (fun model => model.backgroundSignal) equal
    simp [changedBackgroundSignalModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · unfold SelectedCalibratedResidualBackgroundSemanticsAt at equal
    have changed := congrArg (fun model => model.contaminants) equal
    simp [changedContaminantsModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · unfold SelectedCalibratedResidualBackgroundSemanticsAt at equal
    have changed := congrArg (fun model => model.checkSuite) equal
    simp [changedCheckSuiteModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · unfold SelectedCalibratedResidualBackgroundSemanticsAt at equal
    have changed := congrArg (fun model => model.uncertainty) equal
    simp [changedUncertaintyModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · unfold SelectedCalibratedResidualBackgroundSemanticsAt at equal
    have changed := congrArg (fun model => model.regime) equal
    simp [changedRegimeModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed

theorem selected_background_detection_relations_are_not_semantically_inert :
    (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedValidityModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedInstrumentObservesModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedCalibrationReferenceUsedModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedRawSignalRecordedModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedContaminantsSelectedModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedCheckSuiteSelectedModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedCalibrationCalculatedModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedBackgroundSeparatedModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedUncertaintyAssignedModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedChecksAppliedModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedResidualStableModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedContaminantsInsufficientModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedDetectionInterpretationModel) ∧
      ¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedBackgroundDetectedModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    unfold SelectedCalibratedResidualBackgroundSemanticsAt at selected
    have changed := congrArg (fun model => model.validAt false false) selected
    simp [changedValidityModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedCalibratedResidualBackgroundSemanticsAt at selected
    have changed :=
      congrArg (fun model => model.instrumentObservesAt false false false)
        selected
    simp [changedInstrumentObservesModel, sensitivityModel,
      sensitivityContext, selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedCalibratedResidualBackgroundSemanticsAt at selected
    have changed :=
      congrArg
        (fun model => model.calibrationReferenceUsedAt false false false)
        selected
    simp [changedCalibrationReferenceUsedModel, sensitivityModel,
      sensitivityContext, selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedCalibratedResidualBackgroundSemanticsAt at selected
    have changed :=
      congrArg (fun model => model.rawSignalRecordedAt false false false)
        selected
    simp [changedRawSignalRecordedModel, sensitivityModel,
      sensitivityContext, selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedCalibratedResidualBackgroundSemanticsAt at selected
    have changed :=
      congrArg (fun model => model.contaminantsSelectedAt false false false)
        selected
    simp [changedContaminantsSelectedModel, sensitivityModel,
      sensitivityContext, selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedCalibratedResidualBackgroundSemanticsAt at selected
    have changed :=
      congrArg (fun model => model.checkSuiteSelectedAt false false false)
        selected
    simp [changedCheckSuiteSelectedModel, sensitivityModel,
      sensitivityContext, selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedCalibratedResidualBackgroundSemanticsAt at selected
    have changed :=
      congrArg
        (fun model =>
          model.calibrationCalculatedAt false false false false false)
        selected
    simp [changedCalibrationCalculatedModel, sensitivityModel,
      sensitivityContext, selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedCalibratedResidualBackgroundSemanticsAt at selected
    have changed :=
      congrArg
        (fun model => model.backgroundSeparatedAt false false false false)
        selected
    simp [changedBackgroundSeparatedModel, sensitivityModel,
      sensitivityContext, selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedCalibratedResidualBackgroundSemanticsAt at selected
    have changed :=
      congrArg (fun model => model.uncertaintyAssignedAt false false false)
        selected
    simp [changedUncertaintyAssignedModel, sensitivityModel,
      sensitivityContext, selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedCalibratedResidualBackgroundSemanticsAt at selected
    have changed :=
      congrArg (fun model => model.checksAppliedAt false false false false)
        selected
    simp [changedChecksAppliedModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedCalibratedResidualBackgroundSemanticsAt at selected
    have changed :=
      congrArg
        (fun model =>
          model.residualStableAcrossChecksAt false false false false)
        selected
    simp [changedResidualStableModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedCalibratedResidualBackgroundSemanticsAt at selected
    have changed :=
      congrArg
        (fun model =>
          model.selectedContaminantsInsufficientAt false false false false)
        selected
    simp [changedContaminantsInsufficientModel, sensitivityModel,
      sensitivityContext, selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedCalibratedResidualBackgroundSemanticsAt at selected
    have changed :=
      congrArg
        (fun model =>
          model.detectionInterpretationAdmissibleAt false false false)
        selected
    simp [changedDetectionInterpretationModel, sensitivityModel,
      sensitivityContext, selectedModel, modelAt] at changed
  · intro selected
    unfold SelectedCalibratedResidualBackgroundSemanticsAt at selected
    have changed :=
      congrArg (fun model => model.backgroundDetectedAt false false) selected
    simp [changedBackgroundDetectedModel, sensitivityModel,
      sensitivityContext, selectedModel, modelAt] at changed

theorem selected_background_detection_components_are_not_semantically_inert :
    (sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        sensitivityModel ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedDescriptionModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedInstrumentModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedObservationModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedReferenceModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedRawSignalModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedBackgroundSignalModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedContaminantsModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedCheckSuiteModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedUncertaintyModel) ∧
      ¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedRegimeModel) ∧
    ((¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedValidityModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedInstrumentObservesModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedCalibrationReferenceUsedModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedRawSignalRecordedModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedContaminantsSelectedModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedCheckSuiteSelectedModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedCalibrationCalculatedModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedBackgroundSeparatedModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedUncertaintyAssignedModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedChecksAppliedModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedResidualStableModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedContaminantsInsufficientModel) ∧
      (¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedDetectionInterpretationModel) ∧
      ¬sensitivityContext.SelectedCalibratedResidualBackgroundSemanticsAt
        changedBackgroundDetectedModel) :=
  ⟨selected_background_detection_indices_are_distinct,
    selected_background_detection_relations_are_not_semantically_inert⟩

theorem
    direct_sensitivity_model_exhibits_nonvacuous_calibrated_residual_background_detection :
    directSensitivityModel.NonvacuousCalibratedResidualBackgroundDetectionAt := by
  simp [CalibratedResidualBackgroundModel.NonvacuousCalibratedResidualBackgroundDetectionAt,
    CalibratedResidualBackgroundModel.SelectedSetup,
    CalibratedResidualBackgroundModel.BackgroundDetected,
    directSensitivityModel, sensitivityModel, sensitivityContext,
    selectedModel, modelAt]

theorem
    all_ten_selected_indices_directly_change_nonvacuous_calibrated_residual_background_detection :
    directSensitivityModel.NonvacuousCalibratedResidualBackgroundDetectionAt /\
      ¬directChangedDescriptionModel.NonvacuousCalibratedResidualBackgroundDetectionAt /\
      ¬directChangedInstrumentModel.NonvacuousCalibratedResidualBackgroundDetectionAt /\
      ¬directChangedObservationModel.NonvacuousCalibratedResidualBackgroundDetectionAt /\
      ¬directChangedReferenceModel.NonvacuousCalibratedResidualBackgroundDetectionAt /\
      ¬directChangedRawSignalModel.NonvacuousCalibratedResidualBackgroundDetectionAt /\
      ¬directChangedBackgroundSignalModel.NonvacuousCalibratedResidualBackgroundDetectionAt /\
      ¬directChangedContaminantsModel.NonvacuousCalibratedResidualBackgroundDetectionAt /\
      ¬directChangedCheckSuiteModel.NonvacuousCalibratedResidualBackgroundDetectionAt /\
      ¬directChangedUncertaintyModel.NonvacuousCalibratedResidualBackgroundDetectionAt /\
      ¬directChangedRegimeModel.NonvacuousCalibratedResidualBackgroundDetectionAt := by
  refine
    ⟨direct_sensitivity_model_exhibits_nonvacuous_calibrated_residual_background_detection,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [CalibratedResidualBackgroundModel.NonvacuousCalibratedResidualBackgroundDetectionAt,
      CalibratedResidualBackgroundModel.SelectedSetup,
      CalibratedResidualBackgroundModel.BackgroundDetected,
      directChangedDescriptionModel, directChangedInstrumentModel,
      directChangedObservationModel, directChangedReferenceModel,
      directChangedRawSignalModel, directChangedBackgroundSignalModel,
      directChangedContaminantsModel, directChangedCheckSuiteModel,
      directChangedUncertaintyModel, directChangedRegimeModel,
      directSensitivityModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt]

theorem
    all_fourteen_relation_families_directly_change_nonvacuous_calibrated_residual_background_detection :
    directSensitivityModel.NonvacuousCalibratedResidualBackgroundDetectionAt /\
      ¬directChangedValidityModel.NonvacuousCalibratedResidualBackgroundDetectionAt /\
      ¬directChangedInstrumentObservesModel.NonvacuousCalibratedResidualBackgroundDetectionAt /\
      ¬directChangedCalibrationReferenceUsedModel.NonvacuousCalibratedResidualBackgroundDetectionAt /\
      ¬directChangedRawSignalRecordedModel.NonvacuousCalibratedResidualBackgroundDetectionAt /\
      ¬directChangedContaminantsSelectedModel.NonvacuousCalibratedResidualBackgroundDetectionAt /\
      ¬directChangedCheckSuiteSelectedModel.NonvacuousCalibratedResidualBackgroundDetectionAt /\
      ¬directChangedCalibrationCalculatedModel.NonvacuousCalibratedResidualBackgroundDetectionAt /\
      ¬directChangedBackgroundSeparatedModel.NonvacuousCalibratedResidualBackgroundDetectionAt /\
      ¬directChangedUncertaintyAssignedModel.NonvacuousCalibratedResidualBackgroundDetectionAt /\
      ¬directChangedChecksAppliedModel.NonvacuousCalibratedResidualBackgroundDetectionAt /\
      ¬directChangedResidualStableModel.NonvacuousCalibratedResidualBackgroundDetectionAt /\
      ¬directChangedContaminantsInsufficientModel.NonvacuousCalibratedResidualBackgroundDetectionAt /\
      ¬directChangedDetectionInterpretationModel.NonvacuousCalibratedResidualBackgroundDetectionAt /\
      ¬directChangedBackgroundDetectedModel.NonvacuousCalibratedResidualBackgroundDetectionAt := by
  refine
    ⟨direct_sensitivity_model_exhibits_nonvacuous_calibrated_residual_background_detection,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [CalibratedResidualBackgroundModel.NonvacuousCalibratedResidualBackgroundDetectionAt,
      CalibratedResidualBackgroundModel.SelectedSetup,
      CalibratedResidualBackgroundModel.BackgroundDetected,
      directChangedValidityModel, directChangedInstrumentObservesModel,
      directChangedCalibrationReferenceUsedModel,
      directChangedRawSignalRecordedModel,
      directChangedContaminantsSelectedModel,
      directChangedCheckSuiteSelectedModel,
      directChangedCalibrationCalculatedModel,
      directChangedBackgroundSeparatedModel,
      directChangedUncertaintyAssignedModel,
      directChangedChecksAppliedModel, directChangedResidualStableModel,
      directChangedContaminantsInsufficientModel,
      directChangedDetectionInterpretationModel,
      directChangedBackgroundDetectedModel, directSensitivityModel,
      sensitivityModel, sensitivityContext, selectedModel, modelAt]

inductive PhysicalBackgroundDescription where
  | hornResidualAccounting
  | fullMissionSpectralDecomposition
deriving DecidableEq

inductive PhysicalBackgroundInstrument where
  | holmdelHornRadiometer
  | cobeFirasInterferometer
deriving DecidableEq

inductive PhysicalBackgroundObservation where
  | zenith4080MHzObservation
  | fullMissionMicrowaveSpectrum
deriving DecidableEq

inductive PhysicalBackgroundCalibrationReference where
  | hornColdLoadReference
  | firasInternalBlackbody
deriving DecidableEq

inductive PhysicalRawBackgroundSignal where
  | hornAntennaTemperature
  | firasDifferentialInterferogram
deriving DecidableEq

inductive PhysicalDetectedBackground where
  | excessAntennaTemperature
  | fittedBlackbodyMonopole
deriving DecidableEq

inductive PhysicalBackgroundContaminants where
  | atmosphericAndAntennaLosses
  | galacticDustAndDipole
deriving DecidableEq

inductive PhysicalBackgroundCheckSuite where
  | hornPointingAndSeasonChecks
  | firasGalacticCutAndTemplateChecks
deriving DecidableEq

inductive PhysicalBackgroundUncertainty where
  | hornTemperatureError
  | firasSpectralCovariance
deriving DecidableEq

inductive PhysicalBackgroundDetectionRegime where
  | singleFrequencyRadioResidual
  | fullMissionSpectralFit
deriving DecidableEq

def physicalHornBackgroundContext :
    CalibratedResidualBackgroundContext
      PhysicalBackgroundDescription PhysicalBackgroundInstrument
      PhysicalBackgroundObservation PhysicalBackgroundCalibrationReference
      PhysicalRawBackgroundSignal PhysicalDetectedBackground
      PhysicalBackgroundContaminants PhysicalBackgroundCheckSuite
      PhysicalBackgroundUncertainty PhysicalBackgroundDetectionRegime where
  selectedDescription := .hornResidualAccounting
  selectedInstrument := .holmdelHornRadiometer
  selectedObservation := .zenith4080MHzObservation
  selectedCalibrationReference := .hornColdLoadReference
  selectedRawSignal := .hornAntennaTemperature
  selectedBackgroundSignal := .excessAntennaTemperature
  selectedContaminants := .atmosphericAndAntennaLosses
  selectedCheckSuite := .hornPointingAndSeasonChecks
  selectedUncertainty := .hornTemperatureError
  selectedRegime := .singleFrequencyRadioResidual
  validity := {
    validAt := fun description regime =>
      match description, regime with
      | .hornResidualAccounting, .singleFrequencyRadioResidual => True
      | .fullMissionSpectralDecomposition, .fullMissionSpectralFit => True
      | _, _ => False
  }
  instrumentObservesAt := fun instrument observation regime =>
    match instrument, observation, regime with
    | .holmdelHornRadiometer, .zenith4080MHzObservation,
        .singleFrequencyRadioResidual => True
    | .cobeFirasInterferometer, .fullMissionMicrowaveSpectrum,
        .fullMissionSpectralFit => True
    | _, _, _ => False
  calibrationReferenceUsedAt := fun reference instrument regime =>
    match reference, instrument, regime with
    | .hornColdLoadReference, .holmdelHornRadiometer,
        .singleFrequencyRadioResidual => True
    | .firasInternalBlackbody, .cobeFirasInterferometer,
        .fullMissionSpectralFit => True
    | _, _, _ => False
  rawSignalRecordedAt := fun observation rawSignal regime =>
    match observation, rawSignal, regime with
    | .zenith4080MHzObservation, .hornAntennaTemperature,
        .singleFrequencyRadioResidual => True
    | .fullMissionMicrowaveSpectrum, .firasDifferentialInterferogram,
        .fullMissionSpectralFit => True
    | _, _, _ => False
  contaminantsSelectedAt := fun contaminants observation regime =>
    match contaminants, observation, regime with
    | .atmosphericAndAntennaLosses, .zenith4080MHzObservation,
        .singleFrequencyRadioResidual => True
    | .galacticDustAndDipole, .fullMissionMicrowaveSpectrum,
        .fullMissionSpectralFit => True
    | _, _, _ => False
  checkSuiteSelectedAt := fun checks observation regime =>
    match checks, observation, regime with
    | .hornPointingAndSeasonChecks, .zenith4080MHzObservation,
        .singleFrequencyRadioResidual => True
    | .firasGalacticCutAndTemplateChecks, .fullMissionMicrowaveSpectrum,
        .fullMissionSpectralFit => True
    | _, _, _ => False
  calibrationCalculatedAt :=
    fun instrument reference rawSignal uncertainty regime =>
      match instrument, reference, rawSignal, uncertainty, regime with
      | .holmdelHornRadiometer, .hornColdLoadReference,
          .hornAntennaTemperature, .hornTemperatureError,
          .singleFrequencyRadioResidual => True
      | .cobeFirasInterferometer, .firasInternalBlackbody,
          .firasDifferentialInterferogram, .firasSpectralCovariance,
          .fullMissionSpectralFit => True
      | _, _, _, _, _ => False
  backgroundSeparatedAt := fun rawSignal contaminants background regime =>
    match rawSignal, contaminants, background, regime with
    | .hornAntennaTemperature, .atmosphericAndAntennaLosses,
        .excessAntennaTemperature, .singleFrequencyRadioResidual => True
    | .firasDifferentialInterferogram, .galacticDustAndDipole,
        .fittedBlackbodyMonopole, .fullMissionSpectralFit => True
    | _, _, _, _ => False
  uncertaintyAssignedAt := fun background uncertainty regime =>
    match background, uncertainty, regime with
    | .excessAntennaTemperature, .hornTemperatureError,
        .singleFrequencyRadioResidual => True
    | .fittedBlackbodyMonopole, .firasSpectralCovariance,
        .fullMissionSpectralFit => True
    | _, _, _ => False
  checksAppliedAt := fun checks instrument observation regime =>
    match checks, instrument, observation, regime with
    | .hornPointingAndSeasonChecks, .holmdelHornRadiometer,
        .zenith4080MHzObservation, .singleFrequencyRadioResidual => True
    | .firasGalacticCutAndTemplateChecks, .cobeFirasInterferometer,
        .fullMissionMicrowaveSpectrum, .fullMissionSpectralFit => True
    | _, _, _, _ => False
  residualStableAcrossChecksAt :=
    fun background checks uncertainty regime =>
      match background, checks, uncertainty, regime with
      | .excessAntennaTemperature, .hornPointingAndSeasonChecks,
          .hornTemperatureError, .singleFrequencyRadioResidual => True
      | .fittedBlackbodyMonopole, .firasGalacticCutAndTemplateChecks,
          .firasSpectralCovariance, .fullMissionSpectralFit => True
      | _, _, _, _ => False
  selectedContaminantsInsufficientAt :=
    fun contaminants background uncertainty regime =>
      match contaminants, background, uncertainty, regime with
      | .atmosphericAndAntennaLosses, .excessAntennaTemperature,
          .hornTemperatureError, .singleFrequencyRadioResidual => True
      | .galacticDustAndDipole, .fittedBlackbodyMonopole,
          .firasSpectralCovariance, .fullMissionSpectralFit => True
      | _, _, _, _ => False
  detectionInterpretationAdmissibleAt := fun background observation regime =>
    match background, observation, regime with
    | .excessAntennaTemperature, .zenith4080MHzObservation,
        .singleFrequencyRadioResidual => True
    | .fittedBlackbodyMonopole, .fullMissionMicrowaveSpectrum,
        .fullMissionSpectralFit => True
    | _, _, _ => False
  backgroundDetectedAt := fun background regime =>
    match background, regime with
    | .excessAntennaTemperature, .singleFrequencyRadioResidual => True
    | .fittedBlackbodyMonopole, .fullMissionSpectralFit => True
    | _, _ => False

def physicalHornBackgroundModel :=
  physicalHornBackgroundContext.selectedModel

def physicalCalibrationWithoutSeparationContext :=
  { physicalHornBackgroundContext with
    backgroundSeparatedAt := fun rawSignal contaminants background regime =>
      match rawSignal, contaminants, background, regime with
      | .firasDifferentialInterferogram, .galacticDustAndDipole,
          .fittedBlackbodyMonopole, .fullMissionSpectralFit => True
      | _, _, _, _ => False }

def physicalCalibrationWithoutSeparationModel :=
  physicalCalibrationWithoutSeparationContext.selectedModel

def physicalSeparatedBackgroundWithoutUncertaintyContext :=
  { physicalHornBackgroundContext with
    uncertaintyAssignedAt := fun background uncertainty regime =>
      match background, uncertainty, regime with
      | .fittedBlackbodyMonopole, .firasSpectralCovariance,
          .fullMissionSpectralFit => True
      | _, _, _ => False }

def physicalSeparatedBackgroundWithoutUncertaintyModel :=
  physicalSeparatedBackgroundWithoutUncertaintyContext.selectedModel

def physicalBackgroundWithoutForegroundExclusionContext :=
  { physicalHornBackgroundContext with
    selectedContaminantsInsufficientAt :=
      fun contaminants background uncertainty regime =>
        match contaminants, background, uncertainty, regime with
        | .galacticDustAndDipole, .fittedBlackbodyMonopole,
            .firasSpectralCovariance, .fullMissionSpectralFit => True
        | _, _, _, _ => False }

def physicalBackgroundWithoutForegroundExclusionModel :=
  physicalBackgroundWithoutForegroundExclusionContext.selectedModel

def firasFullMissionBackgroundControlContext :
    CalibratedResidualBackgroundContext
      PhysicalBackgroundDescription PhysicalBackgroundInstrument
      PhysicalBackgroundObservation PhysicalBackgroundCalibrationReference
      PhysicalRawBackgroundSignal PhysicalDetectedBackground
      PhysicalBackgroundContaminants PhysicalBackgroundCheckSuite
      PhysicalBackgroundUncertainty PhysicalBackgroundDetectionRegime :=
  { physicalHornBackgroundContext with
    selectedDescription := .fullMissionSpectralDecomposition
    selectedInstrument := .cobeFirasInterferometer
    selectedObservation := .fullMissionMicrowaveSpectrum
    selectedCalibrationReference := .firasInternalBlackbody
    selectedRawSignal := .firasDifferentialInterferogram
    selectedBackgroundSignal := .fittedBlackbodyMonopole
    selectedContaminants := .galacticDustAndDipole
    selectedCheckSuite := .firasGalacticCutAndTemplateChecks
    selectedUncertainty := .firasSpectralCovariance
    selectedRegime := .fullMissionSpectralFit }

def firasFullMissionBackgroundControlModel :=
  firasFullMissionBackgroundControlContext.selectedModel

theorem
    calibrated_background_distinguishes_instruments_residuals_foregrounds_uncertainty_and_controls :
    physicalHornBackgroundModel.instrument ≠
        firasFullMissionBackgroundControlModel.instrument ∧
      physicalHornBackgroundModel.observation ≠
          firasFullMissionBackgroundControlModel.observation ∧
        physicalHornBackgroundModel.calibrationReference ≠
            firasFullMissionBackgroundControlModel.calibrationReference ∧
          physicalHornBackgroundModel.rawSignal ≠
              firasFullMissionBackgroundControlModel.rawSignal ∧
            physicalHornBackgroundModel.backgroundSignal ≠
                firasFullMissionBackgroundControlModel.backgroundSignal ∧
              physicalHornBackgroundModel.contaminants ≠
                  firasFullMissionBackgroundControlModel.contaminants ∧
                physicalCalibrationWithoutSeparationModel.calibrationCalculatedAt
                    .holmdelHornRadiometer .hornColdLoadReference
                      .hornAntennaTemperature .hornTemperatureError
                        .singleFrequencyRadioResidual ∧
                  ¬physicalCalibrationWithoutSeparationModel.backgroundSeparatedAt
                      .hornAntennaTemperature .atmosphericAndAntennaLosses
                        .excessAntennaTemperature
                          .singleFrequencyRadioResidual ∧
                    physicalSeparatedBackgroundWithoutUncertaintyModel.backgroundSeparatedAt
                        .hornAntennaTemperature .atmosphericAndAntennaLosses
                          .excessAntennaTemperature
                            .singleFrequencyRadioResidual ∧
                      ¬physicalSeparatedBackgroundWithoutUncertaintyModel.uncertaintyAssignedAt
                          .excessAntennaTemperature .hornTemperatureError
                            .singleFrequencyRadioResidual ∧
                        physicalBackgroundWithoutForegroundExclusionModel.backgroundDetectedAt
                            .excessAntennaTemperature
                              .singleFrequencyRadioResidual ∧
                          ¬physicalBackgroundWithoutForegroundExclusionModel.selectedContaminantsInsufficientAt
                              .atmosphericAndAntennaLosses
                                .excessAntennaTemperature
                                  .hornTemperatureError
                                    .singleFrequencyRadioResidual ∧
                            ¬physicalBackgroundWithoutForegroundExclusionModel.NonvacuousCalibratedResidualBackgroundDetectionAt ∧
                              physicalHornBackgroundContext.EstablishedCalibratedResidualBackgroundDetectionAt
                                  physicalHornBackgroundModel ∧
                                firasFullMissionBackgroundControlContext.EstablishedCalibratedResidualBackgroundDetectionAt
                                    firasFullMissionBackgroundControlModel := by
  simp [physicalHornBackgroundModel,
    firasFullMissionBackgroundControlModel,
    physicalCalibrationWithoutSeparationModel,
    physicalSeparatedBackgroundWithoutUncertaintyModel,
    physicalBackgroundWithoutForegroundExclusionModel,
    physicalHornBackgroundContext,
    physicalCalibrationWithoutSeparationContext,
    physicalSeparatedBackgroundWithoutUncertaintyContext,
    physicalBackgroundWithoutForegroundExclusionContext,
    firasFullMissionBackgroundControlContext,
    EstablishedCalibratedResidualBackgroundDetectionAt,
    SelectedCalibratedResidualBackgroundSemanticsAt,
    CalibratedResidualBackgroundModel.NonvacuousCalibratedResidualBackgroundDetectionAt,
    CalibratedResidualBackgroundModel.SelectedSetup,
    CalibratedResidualBackgroundModel.BackgroundDetected,
    selectedModel, modelAt]

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalMicrowaveBackgroundSource where
  | penziasWilson1965
  | fixsenEtAl1996
deriving DecidableEq, Repr

inductive PhysicalMicrowaveBackgroundDerivation where
  | singleFrequencyHornForegroundAccounting
  | fullMissionSpatialTemplateAndSpectralDistortionFit
deriving DecidableEq, Repr

inductive PhysicalMicrowaveBackgroundSourceBranch where
  | hornFrequencyAndColdLoad
  | hornAtmosphericOhmicBacklobeAccounting
  | hornResidualIsotropyAndSeasonScope
  | hornProofNoteTwoFrequencyComparison
  | hornCompanionCosmologyScope
  | firasSpatialTemplateDecomposition
  | firasTableFourForegroundAndResidual
  | firasSystematicTemperatureAndDipole
  | firasChemicalAndComptonDistortionLimits
  | firasApproximateBlackbodyScope
deriving DecidableEq, Repr

inductive PhysicalMicrowaveBackgroundScopeClaim where
  | hornCalibratedExcessDetected
  | hornWithinObservationIsotropy
  | firasSystematicQualifiedTemperature
  | firasFiniteConfidenceDistortionBounds
  | hotBigBangInterpretationMayExplainHornResidual
  | residualGalacticContaminationMayAffectDistortionFit
  | oneRadioFrequencyEstablishesPlanckSpectrum
  | hornResidualAloneDerivesHotBigBangCosmology
  | isotropyWithinChecksProvesExactGlobalIsotropy
  | fiftyPartPerMillionResidualIsExactlyZero
  | quotedTemperatureUncertaintyIsPureDetectorNoise
  | finiteConfidenceDistortionBoundsProveZeroDistortion
  | templateSeparationExhaustsAllPossibleForegrounds
deriving DecidableEq, Repr

/-- Actual horn and FIRAS source values, without embedded conclusion proofs. -/
structure PhysicalMicrowaveBackgroundSourceReadout where
  source : PhysicalMicrowaveBackgroundSource
  derivation : PhysicalMicrowaveBackgroundDerivation
  branch : PhysicalMicrowaveBackgroundSourceBranch
  model :
    CalibratedResidualBackgroundModel
      PhysicalBackgroundDescription PhysicalBackgroundInstrument
        PhysicalBackgroundObservation PhysicalBackgroundCalibrationReference
          PhysicalRawBackgroundSignal PhysicalDetectedBackground
            PhysicalBackgroundContaminants PhysicalBackgroundCheckSuite
              PhysicalBackgroundUncertainty PhysicalBackgroundDetectionRegime
  observingFrequencyMegahertzValue : Real
  lowComparisonFrequencyMegahertzValue : Real
  lowComparisonMinimumKelvinValue : Real
  maximumWavelengthPowerValue : Real
  totalAntennaTemperatureKelvinValue : Real
  absoluteCalibrationUncertaintyKelvinValue : Real
  atmosphericTemperatureKelvinValue : Real
  atmosphericUncertaintyKelvinValue : Real
  ohmicLossTemperatureKelvinValue : Real
  ohmicLossUncertaintyKelvinValue : Real
  groundBacklobeUpperBoundKelvinValue : Real
  combinedAntennaLossKelvinValue : Real
  residualTemperatureKelvinValue : Real
  residualUncertaintyKelvinValue : Real
  checkedSeasonMonthCountValue : Nat
  fittedSkyPixelCountValue : Nat
  spatialComponentCountValue : Nat
  galacticTemplateCountValue : Nat
  minimumWavenumberValue : Real
  maximumWavenumberValue : Real
  selectedTableFourWavenumberValue : Real
  selectedMonopolePlanckValue : Real
  selectedMonopoleMeasuredValue : Real
  selectedTableFourResidualValue : Real
  selectedTableFourUncertaintyValue : Real
  selectedGalacticPoleValue : Real
  approximatePeakBrightnessValue : Real
  adoptedTemperatureKelvinValue : Real
  adoptedTemperatureUncertaintyKelvinValue : Real
  detectorNoiseTemperatureKelvinValue : Real
  confidencePercentValue : Real
  dipoleAmplitudeMillikelvinValue : Real
  dipoleUncertaintyMillikelvinValue : Real
  chemicalPotentialValue : Real
  chemicalPotentialUpperBoundValue : Real
  comptonParameterValue : Real
  comptonUpperBoundValue : Real
  coldReferenceCalibrationRetained : Bool
  atmosphericSecantLawRetained : Bool
  seamLossControlRetained : Bool
  groundBacklobeControlRetained : Bool
  checkedSeasonalStabilityRetained : Bool
  isotropyQualifiedByObservedDirections : Bool
  polarizationNullQualifiedByObservations : Bool
  companionCosmologyPresentedOnlyAsPossible : Bool
  frequencyByFrequencyTemplateFitRetained : Bool
  nonzeroGalacticForegroundRetained : Bool
  temperatureUncertaintyDominatedBySystematics : Bool
  exactBlackbodySpectrumEstablished : Bool
  spectralDistortionsExactlyZeroEstablished : Bool
  allForegroundAlternativesExcluded : Bool

def PhysicalHornFrequencyAndColdLoadAt
    (readout : PhysicalMicrowaveBackgroundSourceReadout) : Prop :=
  readout.source = .penziasWilson1965 ∧
    readout.derivation = .singleFrequencyHornForegroundAccounting ∧
      readout.branch = .hornFrequencyAndColdLoad ∧
        readout.model = physicalHornBackgroundModel ∧
          readout.observingFrequencyMegahertzValue = 4080 ∧
            readout.totalAntennaTemperatureKelvinValue = 67 / 10 ∧
              readout.absoluteCalibrationUncertaintyKelvinValue = 3 / 10 ∧
                readout.coldReferenceCalibrationRetained = true

def PhysicalHornAtmosphericOhmicBacklobeAccountingAt
    (readout : PhysicalMicrowaveBackgroundSourceReadout) : Prop :=
  readout.source = .penziasWilson1965 ∧
    readout.derivation = .singleFrequencyHornForegroundAccounting ∧
      readout.branch = .hornAtmosphericOhmicBacklobeAccounting ∧
        readout.model = physicalHornBackgroundModel ∧
          readout.atmosphericTemperatureKelvinValue = 23 / 10 ∧
            readout.atmosphericUncertaintyKelvinValue = 3 / 10 ∧
              readout.ohmicLossTemperatureKelvinValue = 8 / 10 ∧
                readout.ohmicLossUncertaintyKelvinValue = 4 / 10 ∧
                  readout.groundBacklobeUpperBoundKelvinValue = 1 / 10 ∧
                    readout.combinedAntennaLossKelvinValue = 9 / 10 ∧
                      readout.residualTemperatureKelvinValue =
                          readout.totalAntennaTemperatureKelvinValue -
                            readout.atmosphericTemperatureKelvinValue -
                              readout.combinedAntennaLossKelvinValue ∧
                        readout.residualTemperatureKelvinValue = 35 / 10 ∧
                          readout.residualUncertaintyKelvinValue = 1 ∧
                            readout.atmosphericSecantLawRetained = true ∧
                              readout.groundBacklobeControlRetained = true

def PhysicalHornResidualIsotropyAndSeasonScopeAt
    (readout : PhysicalMicrowaveBackgroundSourceReadout) : Prop :=
  readout.source = .penziasWilson1965 ∧
    readout.derivation = .singleFrequencyHornForegroundAccounting ∧
      readout.branch = .hornResidualIsotropyAndSeasonScope ∧
        readout.model = physicalHornBackgroundModel ∧
          0 < readout.residualTemperatureKelvinValue ∧
            0 < readout.residualUncertaintyKelvinValue ∧
              readout.checkedSeasonMonthCountValue = 10 ∧
                readout.checkedSeasonalStabilityRetained = true ∧
                  readout.isotropyQualifiedByObservedDirections = true ∧
                    readout.polarizationNullQualifiedByObservations = true

def PhysicalHornProofNoteTwoFrequencyComparisonAt
    (readout : PhysicalMicrowaveBackgroundSourceReadout) : Prop :=
  readout.source = .penziasWilson1965 ∧
    readout.derivation = .singleFrequencyHornForegroundAccounting ∧
      readout.branch = .hornProofNoteTwoFrequencyComparison ∧
        readout.model = physicalHornBackgroundModel ∧
          readout.observingFrequencyMegahertzValue = 4080 ∧
            readout.lowComparisonFrequencyMegahertzValue = 404 ∧
              readout.lowComparisonMinimumKelvinValue = 16 ∧
                readout.maximumWavelengthPowerValue = 7 / 10

def PhysicalHornCompanionCosmologyScopeAt
    (readout : PhysicalMicrowaveBackgroundSourceReadout) : Prop :=
  readout.source = .penziasWilson1965 ∧
    readout.derivation = .singleFrequencyHornForegroundAccounting ∧
      readout.branch = .hornCompanionCosmologyScope ∧
        readout.model = physicalHornBackgroundModel ∧
          readout.companionCosmologyPresentedOnlyAsPossible = true ∧
            readout.exactBlackbodySpectrumEstablished = false

def PhysicalFirasSpatialTemplateDecompositionAt
    (readout : PhysicalMicrowaveBackgroundSourceReadout) : Prop :=
  readout.source = .fixsenEtAl1996 ∧
    readout.derivation = .fullMissionSpatialTemplateAndSpectralDistortionFit ∧
      readout.branch = .firasSpatialTemplateDecomposition ∧
        readout.model = firasFullMissionBackgroundControlModel ∧
          readout.fittedSkyPixelCountValue = 6068 ∧
            readout.spatialComponentCountValue = 4 ∧
              readout.galacticTemplateCountValue = 2 ∧
                readout.minimumWavenumberValue = 2 ∧
                  readout.maximumWavenumberValue = 21 ∧
                    readout.minimumWavenumberValue <
                        readout.selectedTableFourWavenumberValue ∧
                      readout.selectedTableFourWavenumberValue <
                          readout.maximumWavenumberValue ∧
                        readout.frequencyByFrequencyTemplateFitRetained = true

def PhysicalFirasTableFourForegroundAndResidualAt
    (readout : PhysicalMicrowaveBackgroundSourceReadout) : Prop :=
  readout.source = .fixsenEtAl1996 ∧
    readout.derivation = .fullMissionSpatialTemplateAndSpectralDistortionFit ∧
      readout.branch = .firasTableFourForegroundAndResidual ∧
        readout.model = firasFullMissionBackgroundControlModel ∧
          readout.selectedTableFourWavenumberValue = 227 / 100 ∧
            readout.selectedTableFourResidualValue = 5 ∧
              readout.selectedTableFourUncertaintyValue = 14 ∧
                readout.selectedGalacticPoleValue = 4 ∧
                  readout.selectedMonopoleMeasuredValue =
                      readout.selectedMonopolePlanckValue +
                        readout.selectedTableFourResidualValue ∧
                    readout.approximatePeakBrightnessValue = 400000 ∧
                      0 < readout.selectedTableFourResidualValue ∧
                        readout.selectedTableFourResidualValue /
                            readout.approximatePeakBrightnessValue <
                          50 / 1000000 ∧
                          readout.nonzeroGalacticForegroundRetained = true

def PhysicalFirasSystematicTemperatureAndDipoleAt
    (readout : PhysicalMicrowaveBackgroundSourceReadout) : Prop :=
  readout.source = .fixsenEtAl1996 ∧
    readout.derivation = .fullMissionSpatialTemplateAndSpectralDistortionFit ∧
      readout.branch = .firasSystematicTemperatureAndDipole ∧
        readout.model = firasFullMissionBackgroundControlModel ∧
          readout.adoptedTemperatureKelvinValue = 2728 / 1000 ∧
            readout.adoptedTemperatureUncertaintyKelvinValue = 4 / 1000 ∧
              readout.confidencePercentValue = 95 ∧
                readout.detectorNoiseTemperatureKelvinValue = 1 / 100000 ∧
                  readout.detectorNoiseTemperatureKelvinValue <
                      readout.adoptedTemperatureUncertaintyKelvinValue ∧
                    readout.dipoleAmplitudeMillikelvinValue = 3372 / 1000 ∧
                      readout.dipoleUncertaintyMillikelvinValue = 7 / 1000 ∧
                        readout.temperatureUncertaintyDominatedBySystematics =
                          true

def PhysicalFirasChemicalAndComptonDistortionLimitsAt
    (readout : PhysicalMicrowaveBackgroundSourceReadout) : Prop :=
  readout.source = .fixsenEtAl1996 ∧
    readout.derivation = .fullMissionSpatialTemplateAndSpectralDistortionFit ∧
      readout.branch = .firasChemicalAndComptonDistortionLimits ∧
        readout.model = firasFullMissionBackgroundControlModel ∧
          readout.chemicalPotentialUpperBoundValue = 9 / 100000 ∧
            readout.comptonUpperBoundValue = 15 / 1000000 ∧
              readout.confidencePercentValue = 95 ∧
                |readout.chemicalPotentialValue| <
                    readout.chemicalPotentialUpperBoundValue ∧
                  |readout.comptonParameterValue| <
                      readout.comptonUpperBoundValue ∧
                    readout.spectralDistortionsExactlyZeroEstablished = false

def PhysicalFirasApproximateBlackbodyScopeAt
    (readout : PhysicalMicrowaveBackgroundSourceReadout) : Prop :=
  readout.source = .fixsenEtAl1996 ∧
    readout.derivation = .fullMissionSpatialTemplateAndSpectralDistortionFit ∧
      readout.branch = .firasApproximateBlackbodyScope ∧
        readout.model = firasFullMissionBackgroundControlModel ∧
          0 < readout.selectedTableFourResidualValue ∧
            readout.exactBlackbodySpectrumEstablished = false ∧
              readout.spectralDistortionsExactlyZeroEstablished = false ∧
                readout.allForegroundAlternativesExcluded = false

noncomputable def physicalPenziasWilsonColdLoadReadout :
    PhysicalMicrowaveBackgroundSourceReadout where
  source := .penziasWilson1965
  derivation := .singleFrequencyHornForegroundAccounting
  branch := .hornFrequencyAndColdLoad
  model := physicalHornBackgroundModel
  observingFrequencyMegahertzValue := 4080
  lowComparisonFrequencyMegahertzValue := 404
  lowComparisonMinimumKelvinValue := 16
  maximumWavelengthPowerValue := 7 / 10
  totalAntennaTemperatureKelvinValue := 67 / 10
  absoluteCalibrationUncertaintyKelvinValue := 3 / 10
  atmosphericTemperatureKelvinValue := 23 / 10
  atmosphericUncertaintyKelvinValue := 3 / 10
  ohmicLossTemperatureKelvinValue := 8 / 10
  ohmicLossUncertaintyKelvinValue := 4 / 10
  groundBacklobeUpperBoundKelvinValue := 1 / 10
  combinedAntennaLossKelvinValue := 9 / 10
  residualTemperatureKelvinValue := 35 / 10
  residualUncertaintyKelvinValue := 1
  checkedSeasonMonthCountValue := 10
  fittedSkyPixelCountValue := 6068
  spatialComponentCountValue := 4
  galacticTemplateCountValue := 2
  minimumWavenumberValue := 2
  maximumWavenumberValue := 21
  selectedTableFourWavenumberValue := 227 / 100
  selectedMonopolePlanckValue := 100
  selectedMonopoleMeasuredValue := 105
  selectedTableFourResidualValue := 5
  selectedTableFourUncertaintyValue := 14
  selectedGalacticPoleValue := 4
  approximatePeakBrightnessValue := 400000
  adoptedTemperatureKelvinValue := 2728 / 1000
  adoptedTemperatureUncertaintyKelvinValue := 4 / 1000
  detectorNoiseTemperatureKelvinValue := 1 / 100000
  confidencePercentValue := 95
  dipoleAmplitudeMillikelvinValue := 3372 / 1000
  dipoleUncertaintyMillikelvinValue := 7 / 1000
  chemicalPotentialValue := -(1 / 100000)
  chemicalPotentialUpperBoundValue := 9 / 100000
  comptonParameterValue := -(1 / 1000000)
  comptonUpperBoundValue := 15 / 1000000
  coldReferenceCalibrationRetained := true
  atmosphericSecantLawRetained := true
  seamLossControlRetained := true
  groundBacklobeControlRetained := true
  checkedSeasonalStabilityRetained := true
  isotropyQualifiedByObservedDirections := true
  polarizationNullQualifiedByObservations := true
  companionCosmologyPresentedOnlyAsPossible := true
  frequencyByFrequencyTemplateFitRetained := true
  nonzeroGalacticForegroundRetained := true
  temperatureUncertaintyDominatedBySystematics := true
  exactBlackbodySpectrumEstablished := false
  spectralDistortionsExactlyZeroEstablished := false
  allForegroundAlternativesExcluded := false

noncomputable def physicalPenziasWilsonForegroundAccountingReadout :=
  { physicalPenziasWilsonColdLoadReadout with
    branch := .hornAtmosphericOhmicBacklobeAccounting }

noncomputable def physicalPenziasWilsonQualifiedIsotropyReadout :=
  { physicalPenziasWilsonColdLoadReadout with
    branch := .hornResidualIsotropyAndSeasonScope }

noncomputable def physicalPenziasWilsonProofNoteReadout :=
  { physicalPenziasWilsonColdLoadReadout with
    branch := .hornProofNoteTwoFrequencyComparison }

noncomputable def physicalPenziasWilsonCosmologyScopeReadout :=
  { physicalPenziasWilsonColdLoadReadout with
    branch := .hornCompanionCosmologyScope }

noncomputable def physicalFirasSpatialTemplateReadout :=
  { physicalPenziasWilsonColdLoadReadout with
    source := .fixsenEtAl1996
    derivation := .fullMissionSpatialTemplateAndSpectralDistortionFit
    branch := .firasSpatialTemplateDecomposition
    model := firasFullMissionBackgroundControlModel }

noncomputable def physicalFirasTableFourResidualReadout :=
  { physicalFirasSpatialTemplateReadout with
    branch := .firasTableFourForegroundAndResidual }

noncomputable def physicalFirasTemperatureAndDipoleReadout :=
  { physicalFirasSpatialTemplateReadout with
    branch := .firasSystematicTemperatureAndDipole }

noncomputable def physicalFirasDistortionLimitsReadout :=
  { physicalFirasSpatialTemplateReadout with
    branch := .firasChemicalAndComptonDistortionLimits }

noncomputable def physicalFirasBlackbodyScopeReadout :=
  { physicalFirasSpatialTemplateReadout with
    branch := .firasApproximateBlackbodyScope }

noncomputable def physicalPenziasWilsonColdReferenceErasedControl :=
  { physicalPenziasWilsonColdLoadReadout with
    coldReferenceCalibrationRetained := false }

noncomputable def physicalPenziasWilsonFrequencyChangedControl :=
  { physicalPenziasWilsonColdLoadReadout with
    observingFrequencyMegahertzValue := 404 }

noncomputable def physicalPenziasWilsonAtmosphericForegroundErasedControl :=
  { physicalPenziasWilsonForegroundAccountingReadout with
    atmosphericTemperatureKelvinValue := 0 }

noncomputable def physicalPenziasWilsonOhmicUncertaintyErasedControl :=
  { physicalPenziasWilsonForegroundAccountingReadout with
    ohmicLossUncertaintyKelvinValue := 0 }

noncomputable def physicalPenziasWilsonResidualBudgetChangedControl :=
  { physicalPenziasWilsonForegroundAccountingReadout with
    residualTemperatureKelvinValue := 4 }

noncomputable def physicalPenziasWilsonSeasonalCheckErasedControl :=
  { physicalPenziasWilsonQualifiedIsotropyReadout with
    checkedSeasonalStabilityRetained := false }

noncomputable def physicalPenziasWilsonProofFrequencyConflatedControl :=
  { physicalPenziasWilsonProofNoteReadout with
    lowComparisonFrequencyMegahertzValue := 4080 }

noncomputable def physicalPenziasWilsonCosmologyDeclaredDerivedControl :=
  { physicalPenziasWilsonCosmologyScopeReadout with
    companionCosmologyPresentedOnlyAsPossible := false }

noncomputable def physicalFirasSkyPixelCountChangedControl :=
  { physicalFirasSpatialTemplateReadout with
    fittedSkyPixelCountValue := 6000 }

noncomputable def physicalFirasGalacticTemplateErasedControl :=
  { physicalFirasSpatialTemplateReadout with
    galacticTemplateCountValue := 0 }

noncomputable def physicalFirasTableResidualDeclaredZeroControl :=
  { physicalFirasTableFourResidualReadout with
    selectedTableFourResidualValue := 0 }

noncomputable def physicalFirasGalacticForegroundErasedControl :=
  { physicalFirasTableFourResidualReadout with
    nonzeroGalacticForegroundRetained := false }

noncomputable def physicalFirasSystematicTemperatureErrorErasedControl :=
  { physicalFirasTemperatureAndDipoleReadout with
    adoptedTemperatureUncertaintyKelvinValue := 0 }

noncomputable def physicalFirasDipoleAmplitudeChangedControl :=
  { physicalFirasTemperatureAndDipoleReadout with
    dipoleAmplitudeMillikelvinValue := 3 }

noncomputable def physicalFirasChemicalPotentialBoundChangedControl :=
  { physicalFirasDistortionLimitsReadout with
    chemicalPotentialUpperBoundValue := 1 / 100000 }

noncomputable def physicalFirasComptonBoundChangedControl :=
  { physicalFirasDistortionLimitsReadout with
    comptonUpperBoundValue := 1 / 1000000 }

noncomputable def physicalFirasDistortionsDeclaredExactlyZeroControl :=
  { physicalFirasDistortionLimitsReadout with
    spectralDistortionsExactlyZeroEstablished := true }

noncomputable def physicalFirasBlackbodyDeclaredExactControl :=
  { physicalFirasBlackbodyScopeReadout with
    exactBlackbodySpectrumEstablished := true }

noncomputable def physicalFirasForegroundsDeclaredExhaustedControl :=
  { physicalFirasBlackbodyScopeReadout with
    allForegroundAlternativesExcluded := true }

def physicalMicrowaveBackgroundPossibility :
    PossibilityStatusContext
      PhysicalMicrowaveBackgroundScopeClaim PhysicalMicrowaveBackgroundSource where
  consideredPossibleAt
    | .hotBigBangInterpretationMayExplainHornResidual,
        .penziasWilson1965 => True
    | .residualGalacticContaminationMayAffectDistortionFit,
        .fixsenEtAl1996 => True
    | _, _ => False

def physicalMicrowaveBackgroundEstablishment :
    EstablishmentStatusContext
      PhysicalMicrowaveBackgroundScopeClaim PhysicalMicrowaveBackgroundSource where
  establishedAt
    | .hornCalibratedExcessDetected, .penziasWilson1965 => True
    | .hornWithinObservationIsotropy, .penziasWilson1965 => True
    | .firasSystematicQualifiedTemperature, .fixsenEtAl1996 => True
    | .firasFiniteConfidenceDistortionBounds, .fixsenEtAl1996 => True
    | _, _ => False

theorem physical_horn_residual_retains_4080_mhz_and_calibrated_foreground_budget :
    PhysicalHornFrequencyAndColdLoadAt physicalPenziasWilsonColdLoadReadout ∧
      PhysicalHornAtmosphericOhmicBacklobeAccountingAt
          physicalPenziasWilsonForegroundAccountingReadout ∧
        physicalPenziasWilsonForegroundAccountingReadout.residualTemperatureKelvinValue =
          35 / 10 := by
  norm_num [PhysicalHornFrequencyAndColdLoadAt,
    PhysicalHornAtmosphericOhmicBacklobeAccountingAt,
    physicalPenziasWilsonForegroundAccountingReadout,
    physicalPenziasWilsonColdLoadReadout]

theorem physical_horn_isotropy_proof_note_and_companion_cosmology_are_distinct :
    PhysicalHornResidualIsotropyAndSeasonScopeAt
        physicalPenziasWilsonQualifiedIsotropyReadout ∧
      PhysicalHornProofNoteTwoFrequencyComparisonAt
          physicalPenziasWilsonProofNoteReadout ∧
        PhysicalHornCompanionCosmologyScopeAt
          physicalPenziasWilsonCosmologyScopeReadout := by
  norm_num [PhysicalHornResidualIsotropyAndSeasonScopeAt,
    PhysicalHornProofNoteTwoFrequencyComparisonAt,
    PhysicalHornCompanionCosmologyScopeAt,
    physicalPenziasWilsonQualifiedIsotropyReadout,
    physicalPenziasWilsonProofNoteReadout,
    physicalPenziasWilsonCosmologyScopeReadout,
    physicalPenziasWilsonColdLoadReadout]

theorem physical_firas_templates_retain_6068_pixels_and_two_galactic_components :
    PhysicalFirasSpatialTemplateDecompositionAt
        physicalFirasSpatialTemplateReadout ∧
      physicalFirasSpatialTemplateReadout.fittedSkyPixelCountValue = 6068 := by
  norm_num [PhysicalFirasSpatialTemplateDecompositionAt,
    physicalFirasSpatialTemplateReadout,
    physicalPenziasWilsonColdLoadReadout]

theorem physical_firas_table_four_retains_nonzero_residual_and_galactic_foreground :
    PhysicalFirasTableFourForegroundAndResidualAt
        physicalFirasTableFourResidualReadout ∧
      physicalFirasTableFourResidualReadout.selectedTableFourResidualValue = 5 ∧
        physicalFirasTableFourResidualReadout.selectedGalacticPoleValue = 4 := by
  norm_num [PhysicalFirasTableFourForegroundAndResidualAt,
    physicalFirasTableFourResidualReadout,
    physicalFirasSpatialTemplateReadout,
    physicalPenziasWilsonColdLoadReadout]

theorem physical_firas_temperature_dipole_and_distortion_limits_retain_confidence_scope :
    PhysicalFirasSystematicTemperatureAndDipoleAt
        physicalFirasTemperatureAndDipoleReadout ∧
      PhysicalFirasChemicalAndComptonDistortionLimitsAt
          physicalFirasDistortionLimitsReadout ∧
        physicalFirasTemperatureAndDipoleReadout.confidencePercentValue = 95 := by
  norm_num [PhysicalFirasSystematicTemperatureAndDipoleAt,
    PhysicalFirasChemicalAndComptonDistortionLimitsAt,
    physicalFirasTemperatureAndDipoleReadout,
    physicalFirasDistortionLimitsReadout,
    physicalFirasSpatialTemplateReadout,
    physicalPenziasWilsonColdLoadReadout, abs_of_neg]

theorem horn_frequency_cold_reference_atmosphere_ohmic_error_and_residual_are_independent :
    PhysicalHornFrequencyAndColdLoadAt physicalPenziasWilsonColdLoadReadout ∧
      ¬PhysicalHornFrequencyAndColdLoadAt
          physicalPenziasWilsonColdReferenceErasedControl ∧
        ¬PhysicalHornFrequencyAndColdLoadAt
            physicalPenziasWilsonFrequencyChangedControl ∧
          PhysicalHornAtmosphericOhmicBacklobeAccountingAt
              physicalPenziasWilsonForegroundAccountingReadout ∧
            ¬PhysicalHornAtmosphericOhmicBacklobeAccountingAt
                physicalPenziasWilsonAtmosphericForegroundErasedControl ∧
              ¬PhysicalHornAtmosphericOhmicBacklobeAccountingAt
                  physicalPenziasWilsonOhmicUncertaintyErasedControl ∧
                ¬PhysicalHornAtmosphericOhmicBacklobeAccountingAt
                    physicalPenziasWilsonResidualBudgetChangedControl := by
  norm_num [PhysicalHornFrequencyAndColdLoadAt,
    PhysicalHornAtmosphericOhmicBacklobeAccountingAt,
    physicalPenziasWilsonColdReferenceErasedControl,
    physicalPenziasWilsonFrequencyChangedControl,
    physicalPenziasWilsonAtmosphericForegroundErasedControl,
    physicalPenziasWilsonOhmicUncertaintyErasedControl,
    physicalPenziasWilsonResidualBudgetChangedControl,
    physicalPenziasWilsonForegroundAccountingReadout,
    physicalPenziasWilsonColdLoadReadout]

theorem horn_seasonal_isotropy_proof_frequency_and_cosmology_scope_are_independent :
    PhysicalHornResidualIsotropyAndSeasonScopeAt
        physicalPenziasWilsonQualifiedIsotropyReadout ∧
      ¬PhysicalHornResidualIsotropyAndSeasonScopeAt
          physicalPenziasWilsonSeasonalCheckErasedControl ∧
        PhysicalHornProofNoteTwoFrequencyComparisonAt
            physicalPenziasWilsonProofNoteReadout ∧
          ¬PhysicalHornProofNoteTwoFrequencyComparisonAt
              physicalPenziasWilsonProofFrequencyConflatedControl ∧
            PhysicalHornCompanionCosmologyScopeAt
                physicalPenziasWilsonCosmologyScopeReadout ∧
              ¬PhysicalHornCompanionCosmologyScopeAt
                  physicalPenziasWilsonCosmologyDeclaredDerivedControl := by
  norm_num [PhysicalHornResidualIsotropyAndSeasonScopeAt,
    PhysicalHornProofNoteTwoFrequencyComparisonAt,
    PhysicalHornCompanionCosmologyScopeAt,
    physicalPenziasWilsonSeasonalCheckErasedControl,
    physicalPenziasWilsonProofFrequencyConflatedControl,
    physicalPenziasWilsonCosmologyDeclaredDerivedControl,
    physicalPenziasWilsonQualifiedIsotropyReadout,
    physicalPenziasWilsonProofNoteReadout,
    physicalPenziasWilsonCosmologyScopeReadout,
    physicalPenziasWilsonColdLoadReadout]

theorem firas_pixel_templates_nonzero_residual_and_galactic_foreground_are_independent :
    PhysicalFirasSpatialTemplateDecompositionAt
        physicalFirasSpatialTemplateReadout ∧
      ¬PhysicalFirasSpatialTemplateDecompositionAt
          physicalFirasSkyPixelCountChangedControl ∧
        ¬PhysicalFirasSpatialTemplateDecompositionAt
            physicalFirasGalacticTemplateErasedControl ∧
          PhysicalFirasTableFourForegroundAndResidualAt
              physicalFirasTableFourResidualReadout ∧
            ¬PhysicalFirasTableFourForegroundAndResidualAt
                physicalFirasTableResidualDeclaredZeroControl ∧
              ¬PhysicalFirasTableFourForegroundAndResidualAt
                  physicalFirasGalacticForegroundErasedControl := by
  norm_num [PhysicalFirasSpatialTemplateDecompositionAt,
    PhysicalFirasTableFourForegroundAndResidualAt,
    physicalFirasSkyPixelCountChangedControl,
    physicalFirasGalacticTemplateErasedControl,
    physicalFirasTableResidualDeclaredZeroControl,
    physicalFirasGalacticForegroundErasedControl,
    physicalFirasTableFourResidualReadout,
    physicalFirasSpatialTemplateReadout,
    physicalPenziasWilsonColdLoadReadout]

theorem firas_systematic_temperature_dipole_and_distortion_bounds_are_independent :
    PhysicalFirasSystematicTemperatureAndDipoleAt
        physicalFirasTemperatureAndDipoleReadout ∧
      ¬PhysicalFirasSystematicTemperatureAndDipoleAt
          physicalFirasSystematicTemperatureErrorErasedControl ∧
        ¬PhysicalFirasSystematicTemperatureAndDipoleAt
            physicalFirasDipoleAmplitudeChangedControl ∧
          PhysicalFirasChemicalAndComptonDistortionLimitsAt
              physicalFirasDistortionLimitsReadout ∧
            ¬PhysicalFirasChemicalAndComptonDistortionLimitsAt
                physicalFirasChemicalPotentialBoundChangedControl ∧
              ¬PhysicalFirasChemicalAndComptonDistortionLimitsAt
                  physicalFirasComptonBoundChangedControl ∧
                ¬PhysicalFirasChemicalAndComptonDistortionLimitsAt
                    physicalFirasDistortionsDeclaredExactlyZeroControl := by
  norm_num [PhysicalFirasSystematicTemperatureAndDipoleAt,
    PhysicalFirasChemicalAndComptonDistortionLimitsAt,
    physicalFirasSystematicTemperatureErrorErasedControl,
    physicalFirasDipoleAmplitudeChangedControl,
    physicalFirasChemicalPotentialBoundChangedControl,
    physicalFirasComptonBoundChangedControl,
    physicalFirasDistortionsDeclaredExactlyZeroControl,
    physicalFirasTemperatureAndDipoleReadout,
    physicalFirasDistortionLimitsReadout,
    physicalFirasSpatialTemplateReadout,
    physicalPenziasWilsonColdLoadReadout, abs_of_neg]

theorem firas_small_residual_does_not_supply_exact_blackbody_or_exhaustive_foregrounds :
    PhysicalFirasApproximateBlackbodyScopeAt physicalFirasBlackbodyScopeReadout ∧
      ¬PhysicalFirasApproximateBlackbodyScopeAt
          physicalFirasBlackbodyDeclaredExactControl ∧
        ¬PhysicalFirasApproximateBlackbodyScopeAt
            physicalFirasForegroundsDeclaredExhaustedControl := by
  norm_num [PhysicalFirasApproximateBlackbodyScopeAt,
    physicalFirasBlackbodyDeclaredExactControl,
    physicalFirasForegroundsDeclaredExhaustedControl,
    physicalFirasBlackbodyScopeReadout,
    physicalFirasSpatialTemplateReadout,
    physicalPenziasWilsonColdLoadReadout]

theorem microwave_background_source_overclaims_remain_epistemically_unestablished :
    ¬physicalMicrowaveBackgroundEstablishment.establishedAt
        .oneRadioFrequencyEstablishesPlanckSpectrum .penziasWilson1965 ∧
      ¬physicalMicrowaveBackgroundEstablishment.establishedAt
          .hornResidualAloneDerivesHotBigBangCosmology .penziasWilson1965 ∧
        ¬physicalMicrowaveBackgroundEstablishment.establishedAt
            .isotropyWithinChecksProvesExactGlobalIsotropy .penziasWilson1965 ∧
          ¬physicalMicrowaveBackgroundEstablishment.establishedAt
              .fiftyPartPerMillionResidualIsExactlyZero .fixsenEtAl1996 ∧
            ¬physicalMicrowaveBackgroundEstablishment.establishedAt
                .finiteConfidenceDistortionBoundsProveZeroDistortion
                  .fixsenEtAl1996 ∧
              physicalMicrowaveBackgroundPossibility.TentativeAt
                physicalMicrowaveBackgroundEstablishment
                  .hotBigBangInterpretationMayExplainHornResidual
                    .penziasWilson1965 ∧
                physicalMicrowaveBackgroundPossibility.TentativeAt
                  physicalMicrowaveBackgroundEstablishment
                    .residualGalacticContaminationMayAffectDistortionFit
                      .fixsenEtAl1996 := by
  simp [physicalMicrowaveBackgroundPossibility,
    physicalMicrowaveBackgroundEstablishment,
    PossibilityStatusContext.TentativeAt]

theorem
    microwave_background_sources_distinguish_horn_accounting_firas_templates_temperature_distortions_and_scope :
    PhysicalHornFrequencyAndColdLoadAt physicalPenziasWilsonColdLoadReadout ∧
      PhysicalHornAtmosphericOhmicBacklobeAccountingAt
          physicalPenziasWilsonForegroundAccountingReadout ∧
        PhysicalHornResidualIsotropyAndSeasonScopeAt
            physicalPenziasWilsonQualifiedIsotropyReadout ∧
          PhysicalHornProofNoteTwoFrequencyComparisonAt
              physicalPenziasWilsonProofNoteReadout ∧
            PhysicalHornCompanionCosmologyScopeAt
                physicalPenziasWilsonCosmologyScopeReadout ∧
              PhysicalFirasSpatialTemplateDecompositionAt
                  physicalFirasSpatialTemplateReadout ∧
                PhysicalFirasTableFourForegroundAndResidualAt
                    physicalFirasTableFourResidualReadout ∧
                  PhysicalFirasSystematicTemperatureAndDipoleAt
                      physicalFirasTemperatureAndDipoleReadout ∧
                    PhysicalFirasChemicalAndComptonDistortionLimitsAt
                        physicalFirasDistortionLimitsReadout ∧
                      PhysicalFirasApproximateBlackbodyScopeAt
                          physicalFirasBlackbodyScopeReadout ∧
                        physicalPenziasWilsonColdLoadReadout.source ≠
                            physicalFirasSpatialTemplateReadout.source ∧
                          ¬physicalMicrowaveBackgroundEstablishment.establishedAt
                              .fiftyPartPerMillionResidualIsExactlyZero
                                .fixsenEtAl1996 := by
  refine ⟨physical_horn_residual_retains_4080_mhz_and_calibrated_foreground_budget.1,
    physical_horn_residual_retains_4080_mhz_and_calibrated_foreground_budget.2.1,
    physical_horn_isotropy_proof_note_and_companion_cosmology_are_distinct.1,
    physical_horn_isotropy_proof_note_and_companion_cosmology_are_distinct.2.1,
    physical_horn_isotropy_proof_note_and_companion_cosmology_are_distinct.2.2,
    physical_firas_templates_retain_6068_pixels_and_two_galactic_components.1,
    physical_firas_table_four_retains_nonzero_residual_and_galactic_foreground.1,
    physical_firas_temperature_dipole_and_distortion_limits_retain_confidence_scope.1,
    physical_firas_temperature_dipole_and_distortion_limits_retain_confidence_scope.2.1,
    firas_small_residual_does_not_supply_exact_blackbody_or_exhaustive_foregrounds.1,
    ?_, microwave_background_source_overclaims_remain_epistemically_unestablished.2.2.2.1⟩
  decide

end Countermodels

end CalibratedResidualBackgroundContext

end PhysicsLogic.Framework
