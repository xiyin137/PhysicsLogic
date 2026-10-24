import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ExperimentalSymmetryInference
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import PhysicsLogic.Philosophy.Measurement

/-!
# Controlled Experimental Symmetry Falsification

Wu et al. 1957 and Garwin-Lederman-Weinrich 1957 independently use the same
narrow inference. A calibrated and controlled experiment detects a selected
phenomenon. A physical transformation relates two admissible configurations,
and invariance of the selected law would force the selected observable values
to agree. The controlled record instead distinguishes those values, so the
law is explicitly broken under that transformation.

The component retains that repeated logic without identifying cobalt beta
decay with the pion-muon decay chain, their apparatus, their controls, or
their angular-distribution calculations. Charge conjugation, time reversal,
coupling extraction, particle spin, and later precision measurements remain
paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Philosophy.Symmetry
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ExperimentalInference
open PhysicsLogic.Paradigm.ExperimentalSymmetryInference

universe
  uExperiment uCalibration uControl uRecord uReadout uControlResult
  uAlternative uPhenomenon uTransformation uLaw uState uObservable uValue
  uRegime uTheory uWorld uDerivation

/--
Proof-free ordinary constraint for one controlled physical-symmetry test. It
retains the exact shared-model data, but no paper-local derivation, observed
value distinction, or broken-symmetry conclusion.
-/
structure ControlledSymmetryFalsificationConstraint
    (Experiment : Type uExperiment)
    (Calibration : Type uCalibration)
    (Control : Type uControl)
    (Record : Type uRecord)
    (Readout : Type uReadout)
    (ControlResult : Type uControlResult)
    (Alternative : Type uAlternative)
    (Phenomenon : Type uPhenomenon)
    (Transformation : Type uTransformation)
    (Law : Type uLaw)
    (State : Type uState)
    (Observable : Type uObservable)
    (Value : Type uValue)
    (Regime : Type uRegime) where
  selectedAlternative : Alternative -> Prop
  experiment : Experiment
  calibration : Calibration
  record : Record
  readout : Readout
  phenomenon : Phenomenon
  law : Law
  transformation : Transformation
  observable : Observable
  initialState : State
  transformedState : State
  regime : Regime
  experimental : ExperimentalInferenceContext
    Experiment Calibration Control Record Readout ControlResult Alternative
      Phenomenon Regime
  symmetry : PhysicalSymmetryContext
    Transformation Law State Observable Value Regime

/--
Source-sensitive refinement of the ordinary controlled-test constraint. It
adds one typed paper-local derivation and a proposition-valued realization
relation without storing a proof that the derivation obtains.
-/
structure ControlledSymmetryFalsificationSourceConstraint
    (Experiment : Type uExperiment)
    (Calibration : Type uCalibration)
    (Control : Type uControl)
    (Record : Type uRecord)
    (Readout : Type uReadout)
    (ControlResult : Type uControlResult)
    (Alternative : Type uAlternative)
    (Phenomenon : Type uPhenomenon)
    (Transformation : Type uTransformation)
    (Law : Type uLaw)
    (State : Type uState)
    (Observable : Type uObservable)
    (Value : Type uValue)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  falsificationConstraint :
    ControlledSymmetryFalsificationConstraint
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The controlled symmetry-failure phenomenon, distinct from the apparatus and
paper-local derivation that explain it.
-/
structure ControlledSymmetryFailurePhenomenon
    (Experiment : Type uExperiment)
    (Calibration : Type uCalibration)
    (Control : Type uControl)
    (Record : Type uRecord)
    (Readout : Type uReadout)
    (ControlResult : Type uControlResult)
    (Alternative : Type uAlternative)
    (Phenomenon : Type uPhenomenon)
    (Transformation : Type uTransformation)
    (Law : Type uLaw)
    (State : Type uState)
    (Observable : Type uObservable)
    (Value : Type uValue)
    (Regime : Type uRegime) where
  selectedAlternative : Alternative -> Prop
  experiment : Experiment
  calibration : Calibration
  record : Record
  readout : Readout
  phenomenon : Phenomenon
  law : Law
  transformation : Transformation
  observable : Observable
  initialState : State
  transformedState : State
  regime : Regime
  experimental : ExperimentalInferenceContext
    Experiment Calibration Control Record Readout ControlResult Alternative
      Phenomenon Regime
  symmetry : PhysicalSymmetryContext
    Transformation Law State Observable Value Regime

/--
Proof-free data selected by one controlled symmetry-falsification argument.
Both nested contexts are used by the route; neither is decorative metadata.
-/
structure ControlledSymmetryFalsificationModel
    (Experiment : Type uExperiment)
    (Calibration : Type uCalibration)
    (Control : Type uControl)
    (Record : Type uRecord)
    (Readout : Type uReadout)
    (ControlResult : Type uControlResult)
    (Alternative : Type uAlternative)
    (Phenomenon : Type uPhenomenon)
    (Transformation : Type uTransformation)
    (Law : Type uLaw)
    (State : Type uState)
    (Observable : Type uObservable)
    (Value : Type uValue)
    (Regime : Type uRegime) where
  selectedAlternative : Alternative -> Prop
  experiment : Experiment
  calibration : Calibration
  record : Record
  readout : Readout
  phenomenon : Phenomenon
  law : Law
  transformation : Transformation
  observable : Observable
  initialState : State
  transformedState : State
  regime : Regime
  experimental :
    ExperimentalInferenceContext
      Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Regime
  symmetry :
    PhysicalSymmetryContext Transformation Law State Observable Value Regime

namespace ControlledSymmetryFalsificationModel

variable
  {Experiment : Type uExperiment}
  {Calibration : Type uCalibration}
  {Control : Type uControl}
  {Record : Type uRecord}
  {Readout : Type uReadout}
  {ControlResult : Type uControlResult}
  {Alternative : Type uAlternative}
  {Phenomenon : Type uPhenomenon}
  {Transformation : Type uTransformation}
  {Law : Type uLaw}
  {State : Type uState}
  {Observable : Type uObservable}
  {Value : Type uValue}
  {Regime : Type uRegime}

/-- The selected experiment and physical transformation are nonvacuously set up. -/
def PhysicalTestSetup
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime) : Prop :=
  model.experimental.experimentAdmissibleAt
      model.experiment model.regime /\
    model.symmetry.physicalTransformation model.transformation /\
      model.symmetry.stateTransformsTo
          model.transformation model.initialState model.transformedState /\
        model.symmetry.physicallyAdmissible model.initialState model.regime /\
          model.symmetry.physicallyAdmissible
            model.transformedState model.regime

/-- The detailed paper-local calibration and controls have established detection. -/
def ControlledDetection
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime) : Prop :=
  model.experimental.EstablishedControlledDetectionAt
    model.selectedAlternative model.experiment model.calibration model.record
      model.readout model.phenomenon model.regime

/-- Invariance of the law would force equality for the selected pair. -/
def InvariantPredictionCalculation
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime) : Prop :=
  model.PhysicalTestSetup ->
    model.symmetry.lawInvariantUnder model.law model.transformation ->
      model.symmetry.observableValue model.observable model.initialState =
        model.symmetry.observableValue model.observable model.transformedState

/-- The controlled detection distinguishes the selected observable values. -/
def DetectionDistinctionCalculation
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime) : Prop :=
  model.ControlledDetection ->
    Not
      (model.symmetry.observableValue model.observable model.initialState =
        model.symmetry.observableValue model.observable model.transformedState)

/-- Every direct premise of the shared falsification route. -/
def TechnicalRouteApplicable
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime) : Prop :=
  model.PhysicalTestSetup /\
    model.ControlledDetection /\
      model.InvariantPredictionCalculation /\
        model.DetectionDistinctionCalculation

/--
The direct stopping point: controlled detection, invariant prediction,
observed distinction, and explicit breaking all hold for one actual model.
-/
def NonvacuousControlledSymmetryFalsificationAt
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime) : Prop :=
  ControlledSymmetryFalsificationAt
    model.experimental model.symmetry model.selectedAlternative
      model.experiment model.calibration model.record model.readout
        model.phenomenon model.law model.transformation model.observable
          model.initialState model.transformedState model.regime

/-- The technical route realizes the mature neutral paradigm. -/
theorem technical_route_realizes_controlled_symmetry_falsification
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime)
    (route : model.TechnicalRouteApplicable) :
    model.NonvacuousControlledSymmetryFalsificationAt := by
  rcases route with
    ⟨setup, detection, invariantCalculation, distinctionCalculation⟩
  have invariantPrediction :
      InvariantLawPredictsEqualSelectedValuesAt
        model.symmetry model.law model.transformation model.observable
          model.initialState model.transformedState model.regime :=
    ⟨setup.2.2.1, setup.2.2.2.1, setup.2.2.2.2,
      invariantCalculation setup⟩
  have distinction :
      ControlledDetectionDistinguishesSelectedValuesAt
        model.experimental model.symmetry model.selectedAlternative
          model.experiment model.calibration model.record model.readout
            model.phenomenon model.observable model.initialState
              model.transformedState model.regime :=
    fun established => distinctionCalculation established
  exact
    controlled_distinction_refutes_invariant_physical_symmetry
      model.experimental model.symmetry model.selectedAlternative
        model.experiment model.calibration model.record model.readout
          model.phenomenon model.law model.transformation model.observable
            model.initialState model.transformedState model.regime detection
              setup.2.1 invariantPrediction distinction

end ControlledSymmetryFalsificationModel

/-- The theory using the selected falsification model is a separate role. -/
structure ControlledSymmetryFalsificationTheory
    (Theory : Type uTheory)
    (Experiment : Type uExperiment)
    (Calibration : Type uCalibration)
    (Control : Type uControl)
    (Record : Type uRecord)
    (Readout : Type uReadout)
    (ControlResult : Type uControlResult)
    (Alternative : Type uAlternative)
    (Phenomenon : Type uPhenomenon)
    (Transformation : Type uTransformation)
    (Law : Type uLaw)
    (State : Type uState)
    (Observable : Type uObservable)
    (Value : Type uValue)
    (Regime : Type uRegime) where
  theory : Theory
  model : ControlledSymmetryFalsificationModel
    Experiment Calibration Control Record Readout ControlResult Alternative
      Phenomenon Transformation Law State Observable Value Regime

/-- The represented physical experiment is distinct from model and theory. -/
structure ControlledSymmetryFalsificationWorld
    (World : Type uWorld)
    (Experiment : Type uExperiment)
    (Calibration : Type uCalibration)
    (Control : Type uControl)
    (Record : Type uRecord)
    (Readout : Type uReadout)
    (ControlResult : Type uControlResult)
    (Alternative : Type uAlternative)
    (Phenomenon : Type uPhenomenon)
    (Transformation : Type uTransformation)
    (Law : Type uLaw)
    (State : Type uState)
    (Observable : Type uObservable)
    (Value : Type uValue)
    (Regime : Type uRegime) where
  world : World
  model : ControlledSymmetryFalsificationModel
    Experiment Calibration Control Record Readout ControlResult Alternative
      Phenomenon Transformation Law State Observable Value Regime

/-- Exact claims retained by the cross-paper technical route. -/
inductive ControlledSymmetryFalsificationClaim where
  | selectedControlledSymmetrySemantics
  | physicalTestSetup
  | controlledDetection
  | invariantPredictionCalculation
  | detectionDistinctionCalculation
  | routeApplicable
  | invariantLawPrediction
  | observedValueDistinction
  | explicitSymmetryBreaking
  | nonvacuousControlledSymmetryFalsification
  | establishedControlledSymmetryFalsification
deriving DecidableEq, Repr

/-- Paper-local meanings for theory use and physical representation. -/
structure ControlledSymmetryFalsificationInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Experiment : Type uExperiment)
    (Calibration : Type uCalibration)
    (Control : Type uControl)
    (Record : Type uRecord)
    (Readout : Type uReadout)
    (ControlResult : Type uControlResult)
    (Alternative : Type uAlternative)
    (Phenomenon : Type uPhenomenon)
    (Transformation : Type uTransformation)
    (Law : Type uLaw)
    (State : Type uState)
    (Observable : Type uObservable)
    (Value : Type uValue)
    (Regime : Type uRegime) where
  theoryUsesFalsificationModel :
    Theory ->
      ControlledSymmetryFalsificationModel
        Experiment Calibration Control Record Readout ControlResult Alternative
          Phenomenon Transformation Law State Observable Value Regime -> Prop
  falsificationModelRepresentsWorld :
    ControlledSymmetryFalsificationModel
        Experiment Calibration Control Record Readout ControlResult Alternative
          Phenomenon Transformation Law State Observable Value Regime ->
      World -> Prop
  theoryClaim :
    Theory ->
      ControlledSymmetryFalsificationModel
        Experiment Calibration Control Record Readout ControlResult Alternative
          Phenomenon Transformation Law State Observable Value Regime ->
      ControlledSymmetryFalsificationClaim -> Prop
  physicalClaim :
    World ->
      ControlledSymmetryFalsificationModel
        Experiment Calibration Control Record Readout ControlResult Alternative
          Phenomenon Transformation Law State Observable Value Regime ->
      ControlledSymmetryFalsificationClaim -> Prop

/-- Context-owned selection of all physical indices and both relation bundles. -/
structure ControlledSymmetryFalsificationContext
    (Experiment : Type uExperiment)
    (Calibration : Type uCalibration)
    (Control : Type uControl)
    (Record : Type uRecord)
    (Readout : Type uReadout)
    (ControlResult : Type uControlResult)
    (Alternative : Type uAlternative)
    (Phenomenon : Type uPhenomenon)
    (Transformation : Type uTransformation)
    (Law : Type uLaw)
    (State : Type uState)
    (Observable : Type uObservable)
    (Value : Type uValue)
    (Regime : Type uRegime) where
  selectedAlternative : Alternative -> Prop
  selectedExperiment : Experiment
  selectedCalibration : Calibration
  selectedRecord : Record
  selectedReadout : Readout
  selectedPhenomenon : Phenomenon
  selectedLaw : Law
  selectedTransformation : Transformation
  selectedObservable : Observable
  selectedInitialState : State
  selectedTransformedState : State
  selectedRegime : Regime
  experimental : ExperimentalInferenceContext
    Experiment Calibration Control Record Readout ControlResult Alternative
      Phenomenon Regime
  symmetry : PhysicalSymmetryContext
    Transformation Law State Observable Value Regime

namespace ControlledSymmetryFalsificationContext

variable
  {Experiment : Type uExperiment}
  {Calibration : Type uCalibration}
  {Control : Type uControl}
  {Record : Type uRecord}
  {Readout : Type uReadout}
  {ControlResult : Type uControlResult}
  {Alternative : Type uAlternative}
  {Phenomenon : Type uPhenomenon}
  {Transformation : Type uTransformation}
  {Law : Type uLaw}
  {State : Type uState}
  {Observable : Type uObservable}
  {Value : Type uValue}
  {Regime : Type uRegime}
  (context : ControlledSymmetryFalsificationContext
    Experiment Calibration Control Record Readout ControlResult Alternative
      Phenomenon Transformation Law State Observable Value Regime)

def modelAt
    (selectedAlternative : Alternative -> Prop)
    (experiment : Experiment) (calibration : Calibration)
    (record : Record) (readout : Readout) (phenomenon : Phenomenon)
    (law : Law) (transformation : Transformation) (observable : Observable)
    (initialState transformedState : State) (regime : Regime) :
    ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime where
  selectedAlternative := selectedAlternative
  experiment := experiment
  calibration := calibration
  record := record
  readout := readout
  phenomenon := phenomenon
  law := law
  transformation := transformation
  observable := observable
  initialState := initialState
  transformedState := transformedState
  regime := regime
  experimental := context.experimental
  symmetry := context.symmetry

/-- The unique model selected by this paper-local context. -/
def selectedModel : ControlledSymmetryFalsificationModel
    Experiment Calibration Control Record Readout ControlResult Alternative
      Phenomenon Transformation Law State Observable Value Regime :=
  context.modelAt context.selectedAlternative context.selectedExperiment
    context.selectedCalibration context.selectedRecord context.selectedReadout
      context.selectedPhenomenon context.selectedLaw
        context.selectedTransformation context.selectedObservable
          context.selectedInitialState context.selectedTransformedState
            context.selectedRegime

/-- The ordinary exact-model constraint selected by one falsification model. -/
def selectedControlledSymmetryFalsificationConstraint
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime) :
    ControlledSymmetryFalsificationConstraint
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime where
  selectedAlternative := model.selectedAlternative
  experiment := model.experiment
  calibration := model.calibration
  record := model.record
  readout := model.readout
  phenomenon := model.phenomenon
  law := model.law
  transformation := model.transformation
  observable := model.observable
  initialState := model.initialState
  transformedState := model.transformedState
  regime := model.regime
  experimental := model.experimental
  symmetry := model.symmetry

/-- The source-sensitive constraint selected by one falsification model. -/
def selectedControlledSymmetryFalsificationSourceConstraint
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    ControlledSymmetryFalsificationSourceConstraint
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime
          Derivation where
  falsificationConstraint :=
    selectedControlledSymmetryFalsificationConstraint model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact output-side symmetry-failure phenomenon selected by one model. -/
def selectedControlledSymmetryFailurePhenomenon
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime) :
    ControlledSymmetryFailurePhenomenon
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime where
  selectedAlternative := model.selectedAlternative
  experiment := model.experiment
  calibration := model.calibration
  record := model.record
  readout := model.readout
  phenomenon := model.phenomenon
  law := model.law
  transformation := model.transformation
  observable := model.observable
  initialState := model.initialState
  transformedState := model.transformedState
  regime := model.regime
  experimental := model.experimental
  symmetry := model.symmetry

def SelectedControlledSymmetrySemanticsAt
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime) : Prop :=
  model = context.selectedModel

theorem selected_model_data_are_retained
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime) :
    context.SelectedControlledSymmetrySemanticsAt model ↔
      model = context.selectedModel :=
  Iff.rfl

/-- Exact selection plus the inhabited pre-output physical test setup. -/
def SelectedPhysicalTestSetupAt
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime) : Prop :=
  context.SelectedControlledSymmetrySemanticsAt model /\
    model.PhysicalTestSetup

def RouteApplicableAt
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime) : Prop :=
  context.SelectedControlledSymmetrySemanticsAt model /\
    model.TechnicalRouteApplicable

/--
Direct occurrence of controlled detection, the invariant-law prediction,
the observed value distinction, and explicit failure under the selected
physical transformation.
-/
def SelectedControlledSymmetryFailurePhenomenonAt
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime) : Prop :=
  model.experimental.EstablishedControlledDetectionAt
      model.selectedAlternative model.experiment model.calibration model.record
        model.readout model.phenomenon model.regime /\
    InvariantLawPredictsEqualSelectedValuesAt
      model.symmetry model.law model.transformation model.observable
        model.initialState model.transformedState model.regime /\
      model.symmetry.observableValue model.observable model.initialState ≠
          model.symmetry.observableValue model.observable
            model.transformedState /\
        model.symmetry.ExplicitlyBroken model.law model.transformation

/--
The complete controlled-test route is the ordinary explanatory premise. The
observed distinction and broken-symmetry conclusion are not stored in the
constraint.
-/
def toStructuralExplanationContext
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime) :
    StructuralExplanationContext
      (ControlledSymmetryFalsificationModel
        Experiment Calibration Control Record Readout ControlResult Alternative
          Phenomenon Transformation Law State Observable Value Regime)
      (ControlledSymmetryFalsificationConstraint
        Experiment Calibration Control Record Readout ControlResult Alternative
          Phenomenon Transformation Law State Observable Value Regime)
      (ControlledSymmetryFailurePhenomenon
        Experiment Calibration Control Record Readout ControlResult Alternative
          Phenomenon Transformation Law State Observable Value Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model /\
      constraint =
          selectedControlledSymmetryFalsificationConstraint model /\
        regime = model.regime /\
          context.RouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model /\
      phenomenon = selectedControlledSymmetryFailurePhenomenon model /\
        regime = model.regime /\
          SelectedControlledSymmetryFailurePhenomenonAt candidate

/-- Ordinary structural explanation of controlled symmetry failure. -/
def DirectStructuralControlledSymmetryFalsificationExplanationAt
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime) : Prop :=
  (context.toStructuralExplanationContext model)
    |>.StructurallyExplains model
      (selectedControlledSymmetryFailurePhenomenon model) model.regime

/--
Source-sensitive structural semantics require the ordinary controlled route
and one independently realized typed paper-local derivation.
-/
def toSourceSensitiveStructuralExplanationContext
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (ControlledSymmetryFalsificationModel
        Experiment Calibration Control Record Readout ControlResult Alternative
          Phenomenon Transformation Law State Observable Value Regime)
      (ControlledSymmetryFalsificationSourceConstraint
        Experiment Calibration Control Record Readout ControlResult Alternative
          Phenomenon Transformation Law State Observable Value Regime
            Derivation)
      (ControlledSymmetryFailurePhenomenon
        Experiment Calibration Control Record Readout ControlResult Alternative
          Phenomenon Transformation Law State Observable Value Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model /\
      constraint =
          selectedControlledSymmetryFalsificationSourceConstraint model
            sourceDerivation derivationObtains /\
        regime = model.regime /\
          derivationObtains sourceDerivation /\
            (context.toStructuralExplanationContext model).satisfies
              candidate
                (selectedControlledSymmetryFalsificationConstraint model)
                regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/-- Source-sensitive structural explanation of controlled symmetry failure. -/
def DirectSourceStructuralControlledSymmetryFalsificationExplanationAt
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      (selectedControlledSymmetryFailurePhenomenon model) model.regime

def EstablishedControlledSymmetryFalsificationAt
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime) : Prop :=
  context.SelectedControlledSymmetrySemanticsAt model /\
    model.NonvacuousControlledSymmetryFalsificationAt

def ClaimHoldsAt
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime)
    (claim : ControlledSymmetryFalsificationClaim) : Prop :=
  match claim with
  | .selectedControlledSymmetrySemantics =>
      context.SelectedControlledSymmetrySemanticsAt model
  | .physicalTestSetup => model.PhysicalTestSetup
  | .controlledDetection => model.ControlledDetection
  | .invariantPredictionCalculation => model.InvariantPredictionCalculation
  | .detectionDistinctionCalculation => model.DetectionDistinctionCalculation
  | .routeApplicable => context.RouteApplicableAt model
  | .invariantLawPrediction =>
      InvariantLawPredictsEqualSelectedValuesAt
        model.symmetry model.law model.transformation model.observable
          model.initialState model.transformedState model.regime
  | .observedValueDistinction =>
      Not
        (model.symmetry.observableValue model.observable model.initialState =
          model.symmetry.observableValue model.observable
            model.transformedState)
  | .explicitSymmetryBreaking =>
      model.symmetry.ExplicitlyBroken model.law model.transformation
  | .nonvacuousControlledSymmetryFalsification =>
      model.NonvacuousControlledSymmetryFalsificationAt
  | .establishedControlledSymmetryFalsification =>
      context.EstablishedControlledSymmetryFalsificationAt model

theorem setup_detection_and_calculations_make_route_applicable
    {model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime}
    (selected : context.SelectedControlledSymmetrySemanticsAt model)
    (setup : model.PhysicalTestSetup)
    (detection : model.ControlledDetection)
    (prediction : model.InvariantPredictionCalculation)
    (distinction : model.DetectionDistinctionCalculation) :
    context.RouteApplicableAt model :=
  ⟨selected, setup, detection, prediction, distinction⟩

/--
The applicable controlled-test route directly exhibits symmetry failure
without passing through the established output-led endpoint.
-/
theorem applicable_route_exhibits_controlled_symmetry_failure_phenomenon
    {model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime}
    (applicable : context.RouteApplicableAt model) :
    SelectedControlledSymmetryFailurePhenomenonAt model := by
  rcases applicable with
    ⟨_selected, setup, detection, predictionCalculation,
      distinctionCalculation⟩
  have invariantPrediction :
      InvariantLawPredictsEqualSelectedValuesAt
        model.symmetry model.law model.transformation model.observable
          model.initialState model.transformedState model.regime :=
    ⟨setup.2.2.1, setup.2.2.2.1, setup.2.2.2.2,
      predictionCalculation setup⟩
  have distinction :
      ControlledDetectionDistinguishesSelectedValuesAt
        model.experimental model.symmetry model.selectedAlternative
          model.experiment model.calibration model.record model.readout
            model.phenomenon model.observable model.initialState
              model.transformedState model.regime :=
    fun established => distinctionCalculation established
  exact
    controlled_distinction_refutes_invariant_physical_symmetry
      model.experimental model.symmetry model.selectedAlternative
        model.experiment model.calibration model.record model.readout
          model.phenomenon model.law model.transformation model.observable
            model.initialState model.transformedState model.regime detection
              setup.2.1 invariantPrediction distinction

/--
The raw controlled-test route ordinarily explains the selected symmetry
failure without consuming an established endpoint or paper provenance.
-/
theorem
    applicable_route_realizes_structural_controlled_symmetry_falsification
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime)
    (applicable : context.RouteApplicableAt model) :
    context.DirectStructuralControlledSymmetryFalsificationExplanationAt
      model := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toStructuralExplanationContext model)
      model
      (selectedControlledSymmetryFalsificationConstraint model)
      (selectedControlledSymmetryFailurePhenomenon model) model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨selectedCandidate, _selectedConstraint, _selectedRegime,
        candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_controlled_symmetry_failure_phenomenon
            candidateRoute⟩

/--
An independently realized paper-local derivation and the controlled-test route
source-sensitively explain the selected symmetry failure.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_controlled_symmetry_falsification
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.RouteApplicableAt model) :
    context.DirectSourceStructuralControlledSymmetryFalsificationExplanationAt
      model sourceDerivation derivationObtains := by
  apply
    satisfied_necessitating_constraint_yields_structural_explanation
      (context.toSourceSensitiveStructuralExplanationContext
        model sourceDerivation derivationObtains)
      model
      (selectedControlledSymmetryFalsificationSourceConstraint model
        sourceDerivation derivationObtains)
      (selectedControlledSymmetryFailurePhenomenon model) model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized,
        ⟨rfl, rfl, rfl, applicable⟩⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨selectedCandidate, _selectedConstraint, _selectedRegime,
        _sourceRealized, _sameCandidate, _ordinaryConstraint,
          _ordinaryRegime, candidateRoute⟩
    subst candidate
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_controlled_symmetry_failure_phenomenon
            candidateRoute⟩

/-- Source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_controlled_symmetry_falsification_explanation_exposes_derivation
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralControlledSymmetryFalsificationExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary explanation. -/
theorem
    source_structural_controlled_symmetry_falsification_explanation_entails_ordinary_explanation
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime)
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralControlledSymmetryFalsificationExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralControlledSymmetryFalsificationExplanationAt
      model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  have ordinarySatisfies :
      (context.toStructuralExplanationContext model).satisfies
        model (selectedControlledSymmetryFalsificationConstraint model)
          model.regime :=
    satisfies.2.2.2.2
  exact
    context
      |>.applicable_route_realizes_structural_controlled_symmetry_falsification
        model ordinarySatisfies.2.2.2

/-- Ordinary explanation entails the selected controlled symmetry failure. -/
theorem
    structural_explanation_entails_controlled_symmetry_failure_phenomenon
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime)
    (explanation :
      context.DirectStructuralControlledSymmetryFalsificationExplanationAt
        model) :
    SelectedControlledSymmetryFailurePhenomenonAt model := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model (selectedControlledSymmetryFailurePhenomenon model)
        model.regime explanation
  exact obtains.2.2.2

theorem applicable_route_establishes_controlled_symmetry_falsification
    {model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime}
    (applicable : context.RouteApplicableAt model) :
    context.EstablishedControlledSymmetryFalsificationAt model :=
  ⟨applicable.1,
    model.technical_route_realizes_controlled_symmetry_falsification
      applicable.2⟩

theorem established_falsification_iff_selected_and_nonvacuous
    {model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime} :
    context.EstablishedControlledSymmetryFalsificationAt model <->
      context.SelectedControlledSymmetrySemanticsAt model /\
        model.NonvacuousControlledSymmetryFalsificationAt :=
  Iff.rfl

theorem established_falsification_exhibits_nonvacuous_symmetry_breaking
    {model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime}
    (established :
      context.EstablishedControlledSymmetryFalsificationAt model) :
    model.NonvacuousControlledSymmetryFalsificationAt :=
  established.2

theorem established_falsification_exposes_complete_route
    {model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime}
    (established :
      context.EstablishedControlledSymmetryFalsificationAt model) :
    model.TechnicalRouteApplicable := by
  rcases established with ⟨_selected, detection, prediction, unequal, broken⟩
  have setup : model.PhysicalTestSetup :=
    ⟨detection.1.1.1, broken.1, prediction.1, prediction.2.1,
      prediction.2.2.1⟩
  exact
    ⟨setup, detection, fun _setup => prediction.2.2.2,
      fun _detection => unequal⟩

theorem established_falsification_realizes_every_shared_claim
    {model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime}
    (established :
      context.EstablishedControlledSymmetryFalsificationAt model) :
    forall claim, context.ClaimHoldsAt model claim := by
  intro claim
  have route := context.established_falsification_exposes_complete_route established
  rcases established with ⟨selected, detection, prediction, unequal, broken⟩
  cases claim with
  | selectedControlledSymmetrySemantics => exact selected
  | physicalTestSetup => exact route.1
  | controlledDetection => exact detection
  | invariantPredictionCalculation => exact route.2.2.1
  | detectionDistinctionCalculation => exact route.2.2.2
  | routeApplicable => exact ⟨selected, route⟩
  | invariantLawPrediction => exact prediction
  | observedValueDistinction => exact unequal
  | explicitSymmetryBreaking => exact broken
  | nonvacuousControlledSymmetryFalsification =>
      exact ⟨detection, prediction, unequal, broken⟩
  | establishedControlledSymmetryFalsification =>
      exact ⟨selected, detection, prediction, unequal, broken⟩

def theoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime) :
    ControlledSymmetryFalsificationTheory
      Theory Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Transformation Law State Observable Value
          Regime :=
  ⟨theory, model⟩

def worldAt
    {World : Type uWorld}
    (world : World)
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime) :
    ControlledSymmetryFalsificationWorld
      World Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Transformation Law State Observable Value
          Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : ControlledSymmetryFalsificationInterpretation
      Theory World Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Transformation Law State Observable Value
          Regime) :
    TheoryModelContext
      (ControlledSymmetryFalsificationWorld
        World Experiment Calibration Control Record Readout ControlResult
          Alternative Phenomenon Transformation Law State Observable Value
            Regime)
      (ControlledSymmetryFalsificationTheory
        Theory Experiment Calibration Control Record Readout ControlResult
          Alternative Phenomenon Transformation Law State Observable Value
            Regime)
      (ControlledSymmetryFalsificationModel
        Experiment Calibration Control Record Readout ControlResult Alternative
          Phenomenon Transformation Law State Observable Value Regime)
      ControlledSymmetryFalsificationClaim Unit where
  modelOf model theory :=
    model = theory.model /\
      context.SelectedPhysicalTestSetupAt model /\
        interpretation.theoryUsesFalsificationModel theory.theory model
  represents model world _ :=
    model = world.model /\
      context.SelectedPhysicalTestSetupAt model /\
        interpretation.falsificationModelRepresentsWorld model world.world
  modelEntails model claim _ :=
    context.SelectedControlledSymmetrySemanticsAt model /\
      context.ClaimHoldsAt model claim
  theoryEntails theory claim _ :=
    interpretation.theoryUsesFalsificationModel theory.theory theory.model /\
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _ :=
    interpretation.falsificationModelRepresentsWorld world.model world.world /\
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : ControlledSymmetryFalsificationInterpretation
      Theory World Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Transformation Law State Observable Value
          Regime)
    (theory : Theory) (world : World)
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (theoryAt theory model) () /\
    semantics.ModelConclusionsAreWorldSound
      model (worldAt world model) ()

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : ControlledSymmetryFalsificationInterpretation
      Theory World Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Transformation Law State Observable Value
          Regime)
    {theory : Theory} {world : World}
    {model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime}
    (setup : context.SelectedPhysicalTestSetupAt model)
    (theoryUse : interpretation.theoryUsesFalsificationModel theory model)
    (worldRepresentation :
      interpretation.falsificationModelRepresentsWorld model world)
    (theoryTransfer : forall claim,
      context.ClaimHoldsAt model claim ->
        interpretation.theoryClaim theory model claim)
    (worldTransfer : forall claim,
      context.ClaimHoldsAt model claim ->
        interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, setup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, setup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, worldTransfer claim modelConclusion.2⟩

def TheoryModelGroundedControlledSymmetryFalsificationAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : ControlledSymmetryFalsificationInterpretation
      Theory World Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Transformation Law State Observable Value
          Regime)
    (theory : Theory) (world : World)
    (model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime) : Prop :=
  context.EstablishedControlledSymmetryFalsificationAt model /\
    context.TheoryModelGroundingAt interpretation theory world model

theorem established_falsification_and_grounding_establish_grounded_result
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation : ControlledSymmetryFalsificationInterpretation
      Theory World Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Transformation Law State Observable Value
          Regime}
    {theory : Theory} {world : World}
    {model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime}
    (established : context.EstablishedControlledSymmetryFalsificationAt model)
    (grounding : context.TheoryModelGroundingAt
      interpretation theory world model) :
    context.TheoryModelGroundedControlledSymmetryFalsificationAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_falsification_transfers_every_shared_claim
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation : ControlledSymmetryFalsificationInterpretation
      Theory World Experiment Calibration Control Record Readout ControlResult
        Alternative Phenomenon Transformation Law State Observable Value
          Regime}
    {theory : Theory} {world : World}
    {model : ControlledSymmetryFalsificationModel
      Experiment Calibration Control Record Readout ControlResult Alternative
        Phenomenon Transformation Law State Observable Value Regime}
    (grounded :
      context.TheoryModelGroundedControlledSymmetryFalsificationAt
        interpretation theory world model) :
    forall claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (theoryAt theory model) claim () /\
        (context.toTheoryModelContext interpretation).trueIn
          (worldAt world model) claim () := by
  intro claim
  have claimHolds :=
    context.established_falsification_realizes_every_shared_claim
      grounded.1 claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1, claimHolds⟩
  exact
    ⟨grounded.2.1.2 claim modelConclusion,
      grounded.2.2.2 claim modelConclusion⟩

end ControlledSymmetryFalsificationContext

namespace ControlledSymmetryFalsificationCountermodels

inductive TestState where
  | initial
  | transformed
deriving DecidableEq

inductive TestAlternative where
  | remanentMagnetization
  | detectorDrift
deriving DecidableEq

inductive TestControl where
  | fieldReversal
deriving DecidableEq, Inhabited

/-- Actual selected count, calibration, and null-control data used by the
shared experimental countermodels; the numbers are logical witnesses only. -/
structure TestReadout where
  forwardCountRate : Real
  reflectedCountRate : Real
  calibrationSignal : Real
  fieldReversalResidual : Real

def selectedReadout : TestReadout where
  forwardCountRate := 3
  reflectedCountRate := 5
  calibrationSignal := 1
  fieldReversalResidual := 0

def selectedAlternative (alternative : TestAlternative) : Prop :=
  alternative = .remanentMagnetization

def selectedObservableValue : TestState -> Real
  | .initial => selectedReadout.forwardCountRate
  | .transformed => selectedReadout.reflectedCountRate

def detectedExperiment : ExperimentalInferenceContext
    Unit Unit TestControl Unit TestReadout Real TestAlternative Unit Unit where
  experimentAdmissibleAt := fun _ _ => 0 < selectedReadout.calibrationSignal
  calibrationPerformedAt := fun _ _ _ => 0 < selectedReadout.calibrationSignal
  calibrationAppliesToAt := fun _ _ _ _ => 0 < selectedReadout.calibrationSignal
  recordObtainedAt := fun _ _ _ =>
    0 < selectedReadout.forwardCountRate ∧
      0 < selectedReadout.reflectedCountRate
  recordIndicatesAt := fun _ readout _ =>
    readout.forwardCountRate = selectedReadout.forwardCountRate ∧
      readout.reflectedCountRate = selectedReadout.reflectedCountRate ∧
        readout.calibrationSignal = selectedReadout.calibrationSignal
  controlResultObservedAt := fun control result _ _ =>
    control = .fieldReversal ∧ result = selectedReadout.fieldReversalResidual
  alternativeConsideredAt := fun alternative _ readout _ =>
    0 < readout.forwardCountRate ∧
      (alternative = .remanentMagnetization ∨ alternative = .detectorDrift)
  controlExcludesAlternativeAt := fun control result alternative _ readout _ =>
    control = .fieldReversal ∧
      alternative = .remanentMagnetization ∧
        result = 0 ∧ readout.fieldReversalResidual = 0
  interpretationAdmissibleAt := fun _ readout _ _ =>
    readout.forwardCountRate ≠ readout.reflectedCountRate
  phenomenonDetectedAt := fun _ _ =>
    selectedReadout.forwardCountRate ≠ selectedReadout.reflectedCountRate

def undetectedExperiment : ExperimentalInferenceContext
    Unit Unit TestControl Unit TestReadout Real TestAlternative Unit Unit :=
  { detectedExperiment with
    phenomenonDetectedAt := fun _ _ =>
      selectedReadout.forwardCountRate = selectedReadout.reflectedCountRate }

def brokenPhysicalSymmetry :
    SymmetryContext Unit Unit TestState Unit Real Unit where
  lawInvariantUnder := fun _ _ =>
    selectedReadout.forwardCountRate = selectedReadout.reflectedCountRate
  stateTransformsTo := fun _ source target =>
    source = .initial /\ target = .transformed
  observableValue := fun _ state => selectedObservableValue state
  physicallyAdmissible := fun state _ => 0 < selectedObservableValue state
  selectedStateForLaw := fun _ _ _ => False
  descriptiveReexpression := fun _ =>
    selectedReadout.forwardCountRate = selectedReadout.reflectedCountRate
  physicalTransformation := fun _ =>
    TestState.initial ≠ TestState.transformed
  variationalSymmetry := fun _ _ =>
    selectedReadout.forwardCountRate = selectedReadout.reflectedCountRate
  conservationLaw := fun _ _ =>
    selectedReadout.forwardCountRate = selectedReadout.reflectedCountRate

def invariantPhysicalSymmetry :
    SymmetryContext Unit Unit TestState Unit Real Unit :=
  { brokenPhysicalSymmetry with
    lawInvariantUnder := fun _ _ =>
      selectedReadout.forwardCountRate = selectedReadout.forwardCountRate }

def brokenNonphysicalSymmetry :
    SymmetryContext Unit Unit TestState Unit Real Unit :=
  { brokenPhysicalSymmetry with
    descriptiveReexpression := fun _ =>
      selectedReadout.forwardCountRate = selectedReadout.forwardCountRate
    physicalTransformation := fun _ =>
      selectedReadout.forwardCountRate = selectedReadout.reflectedCountRate }

def modelWith
    (experimental : ExperimentalInferenceContext
      Unit Unit TestControl Unit TestReadout Real TestAlternative Unit Unit)
    (symmetry : SymmetryContext Unit Unit TestState Unit Real Unit) :
    ControlledSymmetryFalsificationModel
      Unit Unit TestControl Unit TestReadout Real TestAlternative Unit Unit
        Unit TestState Unit Real Unit where
  selectedAlternative := selectedAlternative
  experiment := ()
  calibration := ()
  record := ()
  readout := selectedReadout
  phenomenon := ()
  law := ()
  transformation := ()
  observable := ()
  initialState := .initial
  transformedState := .transformed
  regime := ()
  experimental := experimental
  symmetry := symmetry.toPhysicalSymmetryContext

def completedModel := modelWith detectedExperiment brokenPhysicalSymmetry

theorem selected_readout_retains_count_calibration_and_control_values :
    selectedReadout.forwardCountRate = 3 ∧
      selectedReadout.reflectedCountRate = 5 ∧
        selectedReadout.calibrationSignal = 1 ∧
          selectedReadout.fieldReversalResidual = 0 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem completed_model_realizes_nonvacuous_controlled_symmetry_falsification :
    completedModel.NonvacuousControlledSymmetryFalsificationAt := by
  apply completedModel.technical_route_realizes_controlled_symmetry_falsification
  simp [ControlledSymmetryFalsificationModel.TechnicalRouteApplicable,
    ControlledSymmetryFalsificationModel.PhysicalTestSetup,
    ControlledSymmetryFalsificationModel.ControlledDetection,
    ControlledSymmetryFalsificationModel.InvariantPredictionCalculation,
    ControlledSymmetryFalsificationModel.DetectionDistinctionCalculation,
    ExperimentalInferenceContext.EstablishedControlledDetectionAt,
    ExperimentalInferenceContext.ControlledCalibratedReadoutAt,
    ExperimentalInferenceContext.CalibratedReadoutAt,
    ExperimentalInferenceContext.SelectedAlternativesExcludedAt,
    ExperimentalInferenceContext.SelectedAlternativeFamilyAt,
    ExperimentalInferenceContext.AlternativeExcludedByAt,
    ExperimentalInferenceContext.ControlResultAt,
    completedModel, modelWith, detectedExperiment, brokenPhysicalSymmetry,
    selectedAlternative, selectedReadout, selectedObservableValue]

/-- Excluding the selected remanence alternative does not manufacture
exclusion of the separately considered detector-drift hypothesis. -/
theorem selected_field_reversal_control_leaves_detector_drift_open :
    detectedExperiment.SelectedAlternativesExcludedAt
        selectedAlternative () selectedReadout () ∧
      detectedExperiment.AlternativeRemainsOpenAt
        .detectorDrift () selectedReadout () := by
  constructor
  · simp [ExperimentalInferenceContext.SelectedAlternativesExcludedAt,
      ExperimentalInferenceContext.SelectedAlternativeFamilyAt,
      ExperimentalInferenceContext.AlternativeExcludedByAt,
      ExperimentalInferenceContext.ControlResultAt,
      detectedExperiment, selectedAlternative, selectedReadout]
  · constructor
    · norm_num [detectedExperiment, selectedReadout]
    · intro control result _observed exclusion
      simpa [detectedExperiment] using exclusion.2.1

def invariantModel := modelWith detectedExperiment invariantPhysicalSymmetry

theorem controlled_detection_without_invariant_prediction_does_not_falsify_symmetry :
    invariantModel.ControlledDetection /\
      Not invariantModel.InvariantPredictionCalculation /\
        Not invariantModel.NonvacuousControlledSymmetryFalsificationAt := by
  simp [ControlledSymmetryFalsificationModel.ControlledDetection,
    ControlledSymmetryFalsificationModel.InvariantPredictionCalculation,
    ControlledSymmetryFalsificationModel.PhysicalTestSetup,
    ControlledSymmetryFalsificationModel.NonvacuousControlledSymmetryFalsificationAt,
    ControlledSymmetryFalsificationAt,
    ExperimentalInferenceContext.EstablishedControlledDetectionAt,
    ExperimentalInferenceContext.ControlledCalibratedReadoutAt,
    ExperimentalInferenceContext.CalibratedReadoutAt,
    ExperimentalInferenceContext.SelectedAlternativesExcludedAt,
    ExperimentalInferenceContext.SelectedAlternativeFamilyAt,
    ExperimentalInferenceContext.AlternativeExcludedByAt,
    ExperimentalInferenceContext.ControlResultAt,
    invariantModel, modelWith, detectedExperiment, invariantPhysicalSymmetry,
    brokenPhysicalSymmetry, selectedAlternative, selectedReadout,
    selectedObservableValue,
    InvariantLawPredictsEqualSelectedValuesAt]

def undetectedModel := modelWith undetectedExperiment brokenPhysicalSymmetry

theorem physical_symmetry_test_without_controlled_detection_does_not_falsify_symmetry :
    undetectedModel.PhysicalTestSetup /\
      Not undetectedModel.ControlledDetection /\
        Not undetectedModel.NonvacuousControlledSymmetryFalsificationAt := by
  simp [ControlledSymmetryFalsificationModel.PhysicalTestSetup,
    ControlledSymmetryFalsificationModel.ControlledDetection,
    ControlledSymmetryFalsificationModel.NonvacuousControlledSymmetryFalsificationAt,
    ControlledSymmetryFalsificationAt,
    ExperimentalInferenceContext.EstablishedControlledDetectionAt,
    ExperimentalInferenceContext.ControlledCalibratedReadoutAt,
    ExperimentalInferenceContext.CalibratedReadoutAt,
    ExperimentalInferenceContext.SelectedAlternativesExcludedAt,
    ExperimentalInferenceContext.SelectedAlternativeFamilyAt,
    ExperimentalInferenceContext.AlternativeExcludedByAt,
    ExperimentalInferenceContext.ControlResultAt,
    undetectedModel, modelWith, undetectedExperiment, detectedExperiment,
    brokenPhysicalSymmetry, selectedAlternative, selectedReadout,
    selectedObservableValue]

def nonphysicalModel := modelWith detectedExperiment brokenNonphysicalSymmetry

theorem observed_distinction_under_nonphysical_map_is_not_explicit_breaking :
    nonphysicalModel.ControlledDetection /\
      Not
        (nonphysicalModel.symmetry.observableValue
            nonphysicalModel.observable nonphysicalModel.initialState =
          nonphysicalModel.symmetry.observableValue
            nonphysicalModel.observable nonphysicalModel.transformedState) /\
      Not nonphysicalModel.PhysicalTestSetup /\
        Not nonphysicalModel.NonvacuousControlledSymmetryFalsificationAt := by
  simp [ControlledSymmetryFalsificationModel.PhysicalTestSetup,
    ControlledSymmetryFalsificationModel.ControlledDetection,
    ControlledSymmetryFalsificationModel.NonvacuousControlledSymmetryFalsificationAt,
    ControlledSymmetryFalsificationAt,
    ExperimentalInferenceContext.EstablishedControlledDetectionAt,
    ExperimentalInferenceContext.ControlledCalibratedReadoutAt,
    ExperimentalInferenceContext.CalibratedReadoutAt,
    ExperimentalInferenceContext.SelectedAlternativesExcludedAt,
    ExperimentalInferenceContext.SelectedAlternativeFamilyAt,
    ExperimentalInferenceContext.AlternativeExcludedByAt,
    ExperimentalInferenceContext.ControlResultAt,
    PhysicalSymmetryContext.ExplicitlyBroken,
    nonphysicalModel, modelWith, detectedExperiment, brokenNonphysicalSymmetry,
    brokenPhysicalSymmetry, selectedAlternative, selectedReadout,
    selectedObservableValue,
    InvariantLawPredictsEqualSelectedValuesAt]

def completedContext : ControlledSymmetryFalsificationContext
    Unit Unit TestControl Unit TestReadout Real TestAlternative Unit Unit Unit
      TestState Unit Real Unit where
  selectedAlternative := selectedAlternative
  selectedExperiment := ()
  selectedCalibration := ()
  selectedRecord := ()
  selectedReadout := selectedReadout
  selectedPhenomenon := ()
  selectedLaw := ()
  selectedTransformation := ()
  selectedObservable := ()
  selectedInitialState := .initial
  selectedTransformedState := .transformed
  selectedRegime := ()
  experimental := detectedExperiment
  symmetry := brokenPhysicalSymmetry.toPhysicalSymmetryContext

/--
The complete controlled falsification and its ordinary explanation do not
reconstruct a missing source derivation.
-/
theorem
    completed_falsification_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    completedContext.EstablishedControlledSymmetryFalsificationAt
        completedModel /\
      completedContext.DirectStructuralControlledSymmetryFalsificationExplanationAt
        completedModel /\
        ¬(completedContext
          |>.DirectSourceStructuralControlledSymmetryFalsificationExplanationAt
            completedModel () (fun _ : Unit => False)) := by
  have established :
      completedContext.EstablishedControlledSymmetryFalsificationAt
        completedModel :=
    ⟨rfl, completed_model_realizes_nonvacuous_controlled_symmetry_falsification⟩
  have technicalRoute :=
    completedContext.established_falsification_exposes_complete_route
      established
  have route : completedContext.RouteApplicableAt completedModel :=
    ⟨rfl, technicalRoute⟩
  have ordinary :
      completedContext.DirectStructuralControlledSymmetryFalsificationExplanationAt
        completedModel :=
    completedContext
      |>.applicable_route_realizes_structural_controlled_symmetry_falsification
        completedModel route
  have noSourceExplanation :
      ¬(completedContext
        |>.DirectSourceStructuralControlledSymmetryFalsificationExplanationAt
          completedModel () (fun _ : Unit => False)) := by
    intro explanation
    exact
      completedContext
        |>.source_structural_controlled_symmetry_falsification_explanation_exposes_derivation
          completedModel explanation
  exact ⟨established, ordinary, noSourceExplanation⟩

inductive PhysicalParityExperiment where
  | orientedCobaltBetaDecay
  | stoppedMuonDecay
deriving DecidableEq, Repr

inductive PhysicalParityCalibration where
  | cobaltGammaCalibration
  | muonPrecessionCalibration
deriving DecidableEq, Repr

inductive PhysicalParityControl where
  | fieldReversal
  | detectorRotation
deriving DecidableEq, Repr

inductive PhysicalParityRecord where
  | cobaltCountRecord
  | muonCountRecord
deriving DecidableEq, Repr

inductive PhysicalParityPhenomenon where
  | nuclearBetaAsymmetry
  | muonDecayAsymmetry
deriving DecidableEq, Repr

inductive PhysicalParityTransformation where
  | spatialReflection
deriving DecidableEq, Repr

inductive PhysicalParityLaw where
  | nuclearWeakDecay
  | muonWeakDecay
deriving DecidableEq, Repr

inductive PhysicalParityState where
  | cobaltForward
  | cobaltReflected
  | muonForward
  | muonReflected
deriving DecidableEq, Repr

inductive PhysicalParityObservable where
  | cobaltBetaDistribution
  | muonAngularDistribution
deriving DecidableEq, Repr

inductive PhysicalParityRegime where
  | polarizedCobalt
  | stoppedMuonChain
deriving DecidableEq, Repr

def physicalMuonReadout : TestReadout where
  forwardCountRate := 7
  reflectedCountRate := 11
  calibrationSignal := 2
  fieldReversalResidual := 0

def physicalCobaltAlternative : TestAlternative → Prop :=
  fun alternative => alternative = .remanentMagnetization

def physicalMuonAlternative : TestAlternative → Prop :=
  fun alternative => alternative = .detectorDrift

def physicalParityExperimentContext :
    ExperimentalInferenceContext
      PhysicalParityExperiment PhysicalParityCalibration PhysicalParityControl
        PhysicalParityRecord TestReadout Real TestAlternative
          PhysicalParityPhenomenon PhysicalParityRegime where
  experimentAdmissibleAt := fun experiment regime =>
    match experiment, regime with
    | .orientedCobaltBetaDecay, .polarizedCobalt => True
    | .stoppedMuonDecay, .stoppedMuonChain => True
    | _, _ => False
  calibrationPerformedAt := fun calibration experiment regime =>
    match calibration, experiment, regime with
    | .cobaltGammaCalibration, .orientedCobaltBetaDecay,
        .polarizedCobalt => True
    | .muonPrecessionCalibration, .stoppedMuonDecay,
        .stoppedMuonChain => True
    | _, _, _ => False
  calibrationAppliesToAt := fun calibration experiment record regime =>
    match calibration, experiment, record, regime with
    | .cobaltGammaCalibration, .orientedCobaltBetaDecay,
        .cobaltCountRecord, .polarizedCobalt => True
    | .muonPrecessionCalibration, .stoppedMuonDecay,
        .muonCountRecord, .stoppedMuonChain => True
    | _, _, _, _ => False
  recordObtainedAt := fun experiment record regime =>
    match experiment, record, regime with
    | .orientedCobaltBetaDecay, .cobaltCountRecord,
        .polarizedCobalt => True
    | .stoppedMuonDecay, .muonCountRecord, .stoppedMuonChain => True
    | _, _, _ => False
  recordIndicatesAt := fun record readout regime =>
    match record, regime with
    | .cobaltCountRecord, .polarizedCobalt =>
        readout.forwardCountRate = 3 ∧
          readout.reflectedCountRate = 5
    | .muonCountRecord, .stoppedMuonChain =>
        readout.forwardCountRate = 7 ∧
          readout.reflectedCountRate = 11
    | _, _ => False
  controlResultObservedAt := fun control result experiment regime =>
    match control, experiment, regime with
    | .fieldReversal, .orientedCobaltBetaDecay,
        .polarizedCobalt => result = 0
    | .detectorRotation, .stoppedMuonDecay,
        .stoppedMuonChain => result = 0
    | _, _, _ => False
  alternativeConsideredAt := fun alternative experiment _readout regime =>
    match alternative, experiment, regime with
    | .remanentMagnetization, .orientedCobaltBetaDecay,
        .polarizedCobalt => True
    | .detectorDrift, .stoppedMuonDecay, .stoppedMuonChain => True
    | _, _, _ => False
  controlExcludesAlternativeAt :=
    fun control result alternative experiment _readout regime =>
      match control, alternative, experiment, regime with
      | .fieldReversal, .remanentMagnetization,
          .orientedCobaltBetaDecay, .polarizedCobalt => result = 0
      | .detectorRotation, .detectorDrift,
          .stoppedMuonDecay, .stoppedMuonChain => result = 0
      | _, _, _, _ => False
  interpretationAdmissibleAt := fun record readout phenomenon regime =>
    match record, phenomenon, regime with
    | .cobaltCountRecord, .nuclearBetaAsymmetry,
        .polarizedCobalt =>
        readout.forwardCountRate ≠ readout.reflectedCountRate
    | .muonCountRecord, .muonDecayAsymmetry,
        .stoppedMuonChain =>
        readout.forwardCountRate ≠ readout.reflectedCountRate
    | _, _, _ => False
  phenomenonDetectedAt := fun phenomenon regime =>
    match phenomenon, regime with
    | .nuclearBetaAsymmetry, .polarizedCobalt => True
    | .muonDecayAsymmetry, .stoppedMuonChain => True
    | _, _ => False

def physicalParitySymmetryContext :
    PhysicalSymmetryContext
      PhysicalParityTransformation PhysicalParityLaw PhysicalParityState
        PhysicalParityObservable Real PhysicalParityRegime where
  lawInvariantUnder := fun _ _ => False
  stateTransformsTo := fun transformation initial transformed =>
    match transformation, initial, transformed with
    | .spatialReflection, .cobaltForward, .cobaltReflected => True
    | .spatialReflection, .muonForward, .muonReflected => True
    | _, _, _ => False
  observableValue := fun observable state =>
    match observable, state with
    | .cobaltBetaDistribution, .cobaltForward => 3
    | .cobaltBetaDistribution, .cobaltReflected => 5
    | .muonAngularDistribution, .muonForward => 7
    | .muonAngularDistribution, .muonReflected => 11
    | _, _ => 0
  physicallyAdmissible := fun state regime =>
    match state, regime with
    | .cobaltForward, .polarizedCobalt => True
    | .cobaltReflected, .polarizedCobalt => True
    | .muonForward, .stoppedMuonChain => True
    | .muonReflected, .stoppedMuonChain => True
    | _, _ => False
  physicalTransformation := fun _ => True

def physicalCobaltParityContext :
    ControlledSymmetryFalsificationContext
      PhysicalParityExperiment PhysicalParityCalibration PhysicalParityControl
        PhysicalParityRecord TestReadout Real TestAlternative
          PhysicalParityPhenomenon PhysicalParityTransformation
            PhysicalParityLaw PhysicalParityState PhysicalParityObservable
              Real PhysicalParityRegime where
  selectedAlternative := physicalCobaltAlternative
  selectedExperiment := .orientedCobaltBetaDecay
  selectedCalibration := .cobaltGammaCalibration
  selectedRecord := .cobaltCountRecord
  selectedReadout := selectedReadout
  selectedPhenomenon := .nuclearBetaAsymmetry
  selectedLaw := .nuclearWeakDecay
  selectedTransformation := .spatialReflection
  selectedObservable := .cobaltBetaDistribution
  selectedInitialState := .cobaltForward
  selectedTransformedState := .cobaltReflected
  selectedRegime := .polarizedCobalt
  experimental := physicalParityExperimentContext
  symmetry := physicalParitySymmetryContext

def physicalCobaltParityModel :
    ControlledSymmetryFalsificationModel
      PhysicalParityExperiment PhysicalParityCalibration PhysicalParityControl
        PhysicalParityRecord TestReadout Real TestAlternative
          PhysicalParityPhenomenon PhysicalParityTransformation
            PhysicalParityLaw PhysicalParityState PhysicalParityObservable
              Real PhysicalParityRegime :=
  physicalCobaltParityContext.selectedModel

def physicalParityWithoutCalibrationContext :
    ControlledSymmetryFalsificationContext
      PhysicalParityExperiment PhysicalParityCalibration PhysicalParityControl
        PhysicalParityRecord TestReadout Real TestAlternative
          PhysicalParityPhenomenon PhysicalParityTransformation
            PhysicalParityLaw PhysicalParityState PhysicalParityObservable
              Real PhysicalParityRegime :=
  { physicalCobaltParityContext with
    experimental :=
      { physicalParityExperimentContext with
        calibrationPerformedAt := fun calibration experiment regime =>
          match calibration, experiment, regime with
          | .muonPrecessionCalibration, .stoppedMuonDecay,
              .stoppedMuonChain => True
          | _, _, _ => False } }

def physicalParityWithoutCalibrationModel :
    ControlledSymmetryFalsificationModel
      PhysicalParityExperiment PhysicalParityCalibration PhysicalParityControl
        PhysicalParityRecord TestReadout Real TestAlternative
          PhysicalParityPhenomenon PhysicalParityTransformation
            PhysicalParityLaw PhysicalParityState PhysicalParityObservable
              Real PhysicalParityRegime :=
  physicalParityWithoutCalibrationContext.selectedModel

def physicalParityWithoutArtifactExclusionContext :
    ControlledSymmetryFalsificationContext
      PhysicalParityExperiment PhysicalParityCalibration PhysicalParityControl
        PhysicalParityRecord TestReadout Real TestAlternative
          PhysicalParityPhenomenon PhysicalParityTransformation
            PhysicalParityLaw PhysicalParityState PhysicalParityObservable
              Real PhysicalParityRegime :=
  { physicalCobaltParityContext with
    experimental :=
      { physicalParityExperimentContext with
        controlExcludesAlternativeAt :=
          fun control result alternative experiment _readout regime =>
            match control, alternative, experiment, regime with
            | .detectorRotation, .detectorDrift,
                .stoppedMuonDecay, .stoppedMuonChain => result = 0
            | _, _, _, _ => False } }

def physicalParityWithoutArtifactExclusionModel :
    ControlledSymmetryFalsificationModel
      PhysicalParityExperiment PhysicalParityCalibration PhysicalParityControl
        PhysicalParityRecord TestReadout Real TestAlternative
          PhysicalParityPhenomenon PhysicalParityTransformation
            PhysicalParityLaw PhysicalParityState PhysicalParityObservable
              Real PhysicalParityRegime :=
  physicalParityWithoutArtifactExclusionContext.selectedModel

def physicalInvariantParityContext :
    ControlledSymmetryFalsificationContext
      PhysicalParityExperiment PhysicalParityCalibration PhysicalParityControl
        PhysicalParityRecord TestReadout Real TestAlternative
          PhysicalParityPhenomenon PhysicalParityTransformation
            PhysicalParityLaw PhysicalParityState PhysicalParityObservable
              Real PhysicalParityRegime :=
  { physicalCobaltParityContext with
    symmetry :=
      { physicalParitySymmetryContext with
        lawInvariantUnder := fun law transformation =>
          match law, transformation with
          | .nuclearWeakDecay, .spatialReflection => True
          | _, _ => False } }

def physicalInvariantParityModel :
    ControlledSymmetryFalsificationModel
      PhysicalParityExperiment PhysicalParityCalibration PhysicalParityControl
        PhysicalParityRecord TestReadout Real TestAlternative
          PhysicalParityPhenomenon PhysicalParityTransformation
            PhysicalParityLaw PhysicalParityState PhysicalParityObservable
              Real PhysicalParityRegime :=
  physicalInvariantParityContext.selectedModel

def muonParityFalsificationControlContext :
    ControlledSymmetryFalsificationContext
      PhysicalParityExperiment PhysicalParityCalibration PhysicalParityControl
        PhysicalParityRecord TestReadout Real TestAlternative
          PhysicalParityPhenomenon PhysicalParityTransformation
            PhysicalParityLaw PhysicalParityState PhysicalParityObservable
              Real PhysicalParityRegime :=
  { physicalCobaltParityContext with
    selectedAlternative := physicalMuonAlternative
    selectedExperiment := .stoppedMuonDecay
    selectedCalibration := .muonPrecessionCalibration
    selectedRecord := .muonCountRecord
    selectedReadout := physicalMuonReadout
    selectedPhenomenon := .muonDecayAsymmetry
    selectedLaw := .muonWeakDecay
    selectedObservable := .muonAngularDistribution
    selectedInitialState := .muonForward
    selectedTransformedState := .muonReflected
    selectedRegime := .stoppedMuonChain }

def muonParityFalsificationControlModel :
    ControlledSymmetryFalsificationModel
      PhysicalParityExperiment PhysicalParityCalibration PhysicalParityControl
        PhysicalParityRecord TestReadout Real TestAlternative
          PhysicalParityPhenomenon PhysicalParityTransformation
            PhysicalParityLaw PhysicalParityState PhysicalParityObservable
              Real PhysicalParityRegime :=
  muonParityFalsificationControlContext.selectedModel

theorem controlled_parity_tests_distinguish_experiments_readouts_controls_laws_and_artifacts :
    physicalCobaltParityModel.experiment ≠
        muonParityFalsificationControlModel.experiment ∧
      physicalCobaltParityModel.calibration ≠
          muonParityFalsificationControlModel.calibration ∧
        physicalCobaltParityModel.observable ≠
            muonParityFalsificationControlModel.observable ∧
          physicalCobaltParityModel.readout.forwardCountRate ≠
              muonParityFalsificationControlModel.readout.forwardCountRate ∧
            physicalCobaltParityModel.initialState ≠
                physicalCobaltParityModel.transformedState ∧
              ¬physicalParityWithoutCalibrationModel.experimental.calibrationPerformedAt
                  .cobaltGammaCalibration .orientedCobaltBetaDecay
                    .polarizedCobalt ∧
                ¬physicalParityWithoutArtifactExclusionModel.experimental.SelectedAlternativesExcludedAt
                    physicalCobaltAlternative .orientedCobaltBetaDecay
                      selectedReadout .polarizedCobalt ∧
                  physicalInvariantParityModel.symmetry.lawInvariantUnder
                      .nuclearWeakDecay .spatialReflection ∧
                    ¬physicalInvariantParityModel.NonvacuousControlledSymmetryFalsificationAt ∧
                      physicalCobaltParityContext.EstablishedControlledSymmetryFalsificationAt
                          physicalCobaltParityModel ∧
                        muonParityFalsificationControlContext.EstablishedControlledSymmetryFalsificationAt
                            muonParityFalsificationControlModel := by
  have cobaltDetection : physicalCobaltParityModel.ControlledDetection := by
    refine ⟨⟨⟨trivial, trivial, trivial, trivial, ?_⟩, ?_⟩, ?_, trivial⟩
    · exact ⟨rfl, rfl⟩
    · refine ⟨⟨⟨.remanentMagnetization, rfl⟩, ?_⟩, ?_⟩
      · intro alternative selected
        subst alternative
        trivial
      · intro alternative selected
        subst alternative
        exact ⟨.fieldReversal, 0, trivial, ⟨trivial, rfl⟩, rfl⟩
    · change (3 : Real) ≠ 5
      norm_num
  have muonDetection : muonParityFalsificationControlModel.ControlledDetection := by
    refine ⟨⟨⟨trivial, trivial, trivial, trivial, ?_⟩, ?_⟩, ?_, trivial⟩
    · exact ⟨rfl, rfl⟩
    · refine ⟨⟨⟨.detectorDrift, rfl⟩, ?_⟩, ?_⟩
      · intro alternative selected
        subst alternative
        trivial
      · intro alternative selected
        subst alternative
        exact ⟨.detectorRotation, 0, trivial, ⟨trivial, rfl⟩, rfl⟩
    · change (7 : Real) ≠ 11
      norm_num
  have cobaltEstablished :
      physicalCobaltParityContext.EstablishedControlledSymmetryFalsificationAt
        physicalCobaltParityModel := by
    refine ⟨rfl, ?_⟩
    apply physicalCobaltParityModel.technical_route_realizes_controlled_symmetry_falsification
    refine ⟨⟨trivial, trivial, trivial, trivial, trivial⟩,
      cobaltDetection, ?_, ?_⟩
    · intro _setup invariant
      exact False.elim invariant
    · intro _detection
      change (3 : Real) ≠ 5
      norm_num
  have muonEstablished :
      muonParityFalsificationControlContext.EstablishedControlledSymmetryFalsificationAt
        muonParityFalsificationControlModel := by
    refine ⟨rfl, ?_⟩
    apply muonParityFalsificationControlModel
      |>.technical_route_realizes_controlled_symmetry_falsification
    refine ⟨⟨trivial, trivial, trivial, trivial, trivial⟩,
      muonDetection, ?_, ?_⟩
    · intro _setup invariant
      exact False.elim invariant
    · intro _detection
      change (7 : Real) ≠ 11
      norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, cobaltEstablished,
    muonEstablished⟩
  · change PhysicalParityExperiment.orientedCobaltBetaDecay ≠
      .stoppedMuonDecay
    decide
  · change PhysicalParityCalibration.cobaltGammaCalibration ≠
      .muonPrecessionCalibration
    decide
  · change PhysicalParityObservable.cobaltBetaDistribution ≠
      .muonAngularDistribution
    decide
  · change (3 : Real) ≠ 7
    norm_num
  · change PhysicalParityState.cobaltForward ≠ .cobaltReflected
    decide
  · exact id
  · intro excluded
    obtain ⟨control, result, witness⟩ :=
      excluded.2 .remanentMagnetization rfl
    cases control <;> exact witness.2.2
  · trivial
  · intro falsification
    exact falsification.2.2.2.2 trivial

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalParityExperimentSource where
  | wuEtAl1957
  | garwinLedermanWeinrich1957
deriving DecidableEq, Repr

inductive PhysicalParityExperimentDerivation where
  | orientedCobaltGammaCalibrationAndBetaFieldReversal
  | stoppedPionMuonPrecessionAndDelayedPositronCounting
deriving DecidableEq, Repr

inductive PhysicalParityExperimentSourceBranch where
  | wuGammaPolarizationCalibration
  | wuBetaFieldReversalAndPseudoscalar
  | wuIndependentUnpolarizedControls
  | wuApproximateAsymmetryCoefficients
  | wuChargeConjugationAndTimeReversalScope
  | garwinDelayedCoincidenceGate
  | garwinAngularAnalyzerAndPartialPolarization
  | garwinStoppedPionNullControl
  | garwinFiniteAccuracyMomentAndPrecession
  | garwinHighEnergyModelComparison
deriving DecidableEq, Repr

inductive PhysicalParityExperimentScopeClaim where
  | wuOrientedCobaltParityViolation
  | wuConditionalChargeConjugationInference
  | garwinStoppedMuonParityViolation
  | garwinFiniteAccuracyMagneticMoment
  | higherPrecisionMuonMomentExperimentMayBePerformed
  | wuExactAsymmetryCoefficientEstablished
  | wuTimeReversalAlreadyDecided
  | fieldReversalAloneExcludesEveryArtifact
  | garwinPerfectMuonPolarizationEstablished
  | garwinIntrinsicAnalyzerCoefficientExactlyMeasured
  | garwinExactGEqualTwoEstablished
  | garwinFuturePrecisionExperimentAlreadyPerformed
  | oneAngularFitUniquelySelectsNeutrinoTheory
  | cobaltAndMuonExperimentsAreSamePhysicalProcess
deriving DecidableEq, Repr

/-- Distinct cobalt and stopped-muon experimental source data. -/
structure PhysicalParityExperimentSourceReadout where
  source : PhysicalParityExperimentSource
  derivation : PhysicalParityExperimentDerivation
  branch : PhysicalParityExperimentSourceBranch
  model :
    ControlledSymmetryFalsificationModel
      PhysicalParityExperiment PhysicalParityCalibration PhysicalParityControl
        PhysicalParityRecord TestReadout Real TestAlternative
          PhysicalParityPhenomenon PhysicalParityTransformation
            PhysicalParityLaw PhysicalParityState PhysicalParityObservable
              Real PhysicalParityRegime
  coldEquatorialGammaRateValue : Real
  coldPolarGammaRateValue : Real
  coldGammaAnisotropyValue : Real
  warmEquatorialGammaRateValue : Real
  warmPolarGammaRateValue : Real
  warmGammaAnisotropyValue : Real
  upwardFieldColdBetaRateValue : Real
  downwardFieldColdBetaRateValue : Real
  warmBetaNormalizationValue : Real
  upwardFieldWarmBetaRateValue : Real
  downwardFieldWarmBetaRateValue : Real
  unpolarizedDiskAsymmetryValue : Real
  rubbedSaltAsymmetryValue : Real
  nuclearSpinDirectionValue : Real
  initialBetaMomentumDirectionValue : Real
  reflectedBetaMomentumDirectionValue : Real
  initialSpinMomentumPseudoscalarValue : Real
  reflectedSpinMomentumPseudoscalarValue : Real
  polarizationFractionValue : Real
  betaSpeedFractionValue : Real
  signedCobaltAlphaValue : Real
  cobaltAlphaMagnitudeValue : Real
  cobaltBetaMagnitudeValue : Real
  roughAlphaReferenceValue : Real
  roughBetaReferenceValue : Real
  roughEstimateToleranceValue : Real
  warmupMinutesValue : Real
  gateStartMicrosecondsValue : Real
  gateEndMicrosecondsValue : Real
  gateDurationMicrosecondsValue : Real
  ordinaryElectronThresholdMevValue : Real
  highEnergyElectronThresholdMevValue : Real
  theoreticalIntrinsicAnalyzerCoefficientValue : Real
  muonPolarizationFractionValue : Real
  observedAnalyzerCoefficientValue : Real
  theoreticalForwardAngularRateValue : Real
  theoreticalBackwardAngularRateValue : Real
  observedForwardAngularRateValue : Real
  stoppedPionControlRatioValue : Real
  stoppedPionControlUncertaintyValue : Real
  extractedMuonGValue : Real
  extractedMuonGUncertaintyValue : Real
  detectorRotationDegreesValue : Real
  inferredPrecessionDegreesValue : Real
  highEnergyPredictedRatioValue : Real
  highEnergyObservedRatioValue : Real
  highEnergyObservedUncertaintyValue : Real
  emulsionPeakValleyRatioValue : Real
  emulsionPeakValleyUncertaintyValue : Real
  gammaAnisotropyUsedForPolarization : Bool
  warmupTracksPolarizationLoss : Bool
  polarizingFieldDirectionsCompared : Bool
  remanentMagnetizationAlternativeExcluded : Bool
  independentUnpolarizedSpecimensTested : Bool
  spinUnchangedUnderSpatialReflection : Bool
  momentumChangesSignUnderSpatialReflection : Bool
  roughCoefficientEstimatesQualified : Bool
  exactCobaltAsymmetryCoefficientEstablished : Bool
  chargeConjugationInferenceUsesAdditionalTheorem : Bool
  timeReversalExperimentCompleted : Bool
  delayedCoincidenceGateRetained : Bool
  angularFitIncludesGateAndDetectorSmearing : Bool
  fullMuonPolarizationEstablished : Bool
  exactIntrinsicAnalyzerCoefficientEstablished : Bool
  carbonMagneticFieldUncertaintyRetained : Bool
  exactMuonGEqualTwoEstablished : Bool
  higherPrecisionMomentExperimentCompleted : Bool
  uniqueTwoComponentNeutrinoTheoryEstablished : Bool

def PhysicalWuGammaPolarizationCalibrationAt
    (readout : PhysicalParityExperimentSourceReadout) : Prop :=
  readout.source = .wuEtAl1957 ∧
    readout.derivation =
        .orientedCobaltGammaCalibrationAndBetaFieldReversal ∧
      readout.branch = .wuGammaPolarizationCalibration ∧
        readout.model = physicalCobaltParityModel ∧
          0 < readout.coldEquatorialGammaRateValue ∧
            0 < readout.coldPolarGammaRateValue ∧
              readout.coldGammaAnisotropyValue =
                  (readout.coldEquatorialGammaRateValue -
                    readout.coldPolarGammaRateValue) /
                      readout.coldEquatorialGammaRateValue ∧
                0 < readout.coldGammaAnisotropyValue ∧
                  readout.warmGammaAnisotropyValue =
                      (readout.warmEquatorialGammaRateValue -
                        readout.warmPolarGammaRateValue) /
                          readout.warmEquatorialGammaRateValue ∧
                    readout.warmGammaAnisotropyValue = 0 ∧
                      readout.gammaAnisotropyUsedForPolarization = true

def PhysicalWuBetaFieldReversalAndPseudoscalarAt
    (readout : PhysicalParityExperimentSourceReadout) : Prop :=
  readout.source = .wuEtAl1957 ∧
    readout.derivation =
        .orientedCobaltGammaCalibrationAndBetaFieldReversal ∧
      readout.branch = .wuBetaFieldReversalAndPseudoscalar ∧
        readout.model = physicalCobaltParityModel ∧
          0 < readout.warmBetaNormalizationValue ∧
            readout.upwardFieldColdBetaRateValue <
                readout.warmBetaNormalizationValue ∧
              readout.warmBetaNormalizationValue <
                  readout.downwardFieldColdBetaRateValue ∧
                readout.upwardFieldWarmBetaRateValue =
                    readout.warmBetaNormalizationValue ∧
                  readout.downwardFieldWarmBetaRateValue =
                      readout.warmBetaNormalizationValue ∧
                    readout.initialSpinMomentumPseudoscalarValue =
                        readout.nuclearSpinDirectionValue *
                          readout.initialBetaMomentumDirectionValue ∧
                      readout.reflectedSpinMomentumPseudoscalarValue =
                          readout.nuclearSpinDirectionValue *
                            readout.reflectedBetaMomentumDirectionValue ∧
                        readout.reflectedSpinMomentumPseudoscalarValue =
                            -readout.initialSpinMomentumPseudoscalarValue ∧
                          readout.spinUnchangedUnderSpatialReflection = true ∧
                            readout.momentumChangesSignUnderSpatialReflection =
                              true

def PhysicalWuIndependentUnpolarizedControlsAt
    (readout : PhysicalParityExperimentSourceReadout) : Prop :=
  readout.source = .wuEtAl1957 ∧
    readout.derivation =
        .orientedCobaltGammaCalibrationAndBetaFieldReversal ∧
      readout.branch = .wuIndependentUnpolarizedControls ∧
        readout.model = physicalCobaltParityModel ∧
          readout.unpolarizedDiskAsymmetryValue = 0 ∧
            readout.rubbedSaltAsymmetryValue = 0 ∧
              readout.polarizingFieldDirectionsCompared = true ∧
                readout.remanentMagnetizationAlternativeExcluded = true ∧
                  readout.independentUnpolarizedSpecimensTested = true

def PhysicalWuApproximateAsymmetryCoefficientsAt
    (readout : PhysicalParityExperimentSourceReadout) : Prop :=
  readout.source = .wuEtAl1957 ∧
    readout.derivation =
        .orientedCobaltGammaCalibrationAndBetaFieldReversal ∧
      readout.branch = .wuApproximateAsymmetryCoefficients ∧
        readout.model = physicalCobaltParityModel ∧
          readout.polarizationFractionValue = 3 / 5 ∧
            readout.betaSpeedFractionValue = 3 / 5 ∧
              readout.roughAlphaReferenceValue = 2 / 5 ∧
                readout.roughBetaReferenceValue = 7 / 10 ∧
                  readout.cobaltAlphaMagnitudeValue =
                      readout.cobaltBetaMagnitudeValue *
                        readout.polarizationFractionValue ∧
                    readout.signedCobaltAlphaValue =
                        -readout.cobaltAlphaMagnitudeValue ∧
                      |readout.cobaltAlphaMagnitudeValue -
                          readout.roughAlphaReferenceValue| <
                        readout.roughEstimateToleranceValue ∧
                        readout.roughCoefficientEstimatesQualified = true ∧
                          readout.exactCobaltAsymmetryCoefficientEstablished =
                            false

def PhysicalWuChargeConjugationAndTimeReversalScopeAt
    (readout : PhysicalParityExperimentSourceReadout) : Prop :=
  readout.source = .wuEtAl1957 ∧
    readout.derivation =
        .orientedCobaltGammaCalibrationAndBetaFieldReversal ∧
      readout.branch = .wuChargeConjugationAndTimeReversalScope ∧
        readout.model = physicalCobaltParityModel ∧
          readout.chargeConjugationInferenceUsesAdditionalTheorem = true ∧
            readout.timeReversalExperimentCompleted = false

def PhysicalGarwinDelayedCoincidenceGateAt
    (readout : PhysicalParityExperimentSourceReadout) : Prop :=
  readout.source = .garwinLedermanWeinrich1957 ∧
    readout.derivation =
        .stoppedPionMuonPrecessionAndDelayedPositronCounting ∧
      readout.branch = .garwinDelayedCoincidenceGate ∧
        readout.model = muonParityFalsificationControlModel ∧
          readout.gateStartMicrosecondsValue = 3 / 4 ∧
            readout.gateEndMicrosecondsValue = 2 ∧
              readout.gateDurationMicrosecondsValue = 5 / 4 ∧
                readout.gateEndMicrosecondsValue -
                    readout.gateStartMicrosecondsValue =
                  readout.gateDurationMicrosecondsValue ∧
                  readout.ordinaryElectronThresholdMevValue = 25 ∧
                    readout.delayedCoincidenceGateRetained = true

def PhysicalGarwinAngularAnalyzerAndPartialPolarizationAt
    (readout : PhysicalParityExperimentSourceReadout) : Prop :=
  readout.source = .garwinLedermanWeinrich1957 ∧
    readout.derivation =
        .stoppedPionMuonPrecessionAndDelayedPositronCounting ∧
      readout.branch = .garwinAngularAnalyzerAndPartialPolarization ∧
        readout.model = muonParityFalsificationControlModel ∧
          readout.theoreticalIntrinsicAnalyzerCoefficientValue = -(1 / 3) ∧
            readout.theoreticalForwardAngularRateValue =
                1 + readout.theoreticalIntrinsicAnalyzerCoefficientValue ∧
              readout.theoreticalBackwardAngularRateValue =
                  1 - readout.theoreticalIntrinsicAnalyzerCoefficientValue ∧
                0 < readout.muonPolarizationFractionValue ∧
                  readout.muonPolarizationFractionValue < 1 ∧
                    readout.observedAnalyzerCoefficientValue =
                        readout.muonPolarizationFractionValue *
                          readout.theoreticalIntrinsicAnalyzerCoefficientValue ∧
                      readout.observedForwardAngularRateValue =
                          1 + readout.observedAnalyzerCoefficientValue ∧
                        readout.angularFitIncludesGateAndDetectorSmearing =
                          true ∧
                          readout.fullMuonPolarizationEstablished = false ∧
                            readout.exactIntrinsicAnalyzerCoefficientEstablished =
                              false

def PhysicalGarwinStoppedPionNullControlAt
    (readout : PhysicalParityExperimentSourceReadout) : Prop :=
  readout.source = .garwinLedermanWeinrich1957 ∧
    readout.derivation =
        .stoppedPionMuonPrecessionAndDelayedPositronCounting ∧
      readout.branch = .garwinStoppedPionNullControl ∧
        readout.model = muonParityFalsificationControlModel ∧
          readout.stoppedPionControlRatioValue = 989 / 1000 ∧
            readout.stoppedPionControlUncertaintyValue = 28 / 1000 ∧
              |readout.stoppedPionControlRatioValue - 1| ≤
                readout.stoppedPionControlUncertaintyValue

def PhysicalGarwinFiniteAccuracyMomentAndPrecessionAt
    (readout : PhysicalParityExperimentSourceReadout) : Prop :=
  readout.source = .garwinLedermanWeinrich1957 ∧
    readout.derivation =
        .stoppedPionMuonPrecessionAndDelayedPositronCounting ∧
      readout.branch = .garwinFiniteAccuracyMomentAndPrecession ∧
        readout.model = muonParityFalsificationControlModel ∧
          readout.extractedMuonGValue = 2 ∧
            readout.extractedMuonGUncertaintyValue = 1 / 10 ∧
              readout.detectorRotationDegreesValue = 35 ∧
                readout.inferredPrecessionDegreesValue = 37 ∧
                  readout.carbonMagneticFieldUncertaintyRetained = true ∧
                    readout.exactMuonGEqualTwoEstablished = false ∧
                      readout.higherPrecisionMomentExperimentCompleted = false

def PhysicalGarwinHighEnergyModelComparisonAt
    (readout : PhysicalParityExperimentSourceReadout) : Prop :=
  readout.source = .garwinLedermanWeinrich1957 ∧
    readout.derivation =
        .stoppedPionMuonPrecessionAndDelayedPositronCounting ∧
      readout.branch = .garwinHighEnergyModelComparison ∧
        readout.model = muonParityFalsificationControlModel ∧
          readout.highEnergyElectronThresholdMevValue = 35 ∧
            readout.highEnergyPredictedRatioValue = 5 / 2 ∧
              readout.highEnergyObservedRatioValue = 192 / 100 ∧
                readout.highEnergyObservedUncertaintyValue = 19 / 100 ∧
                  readout.emulsionPeakValleyRatioValue = 140 / 100 ∧
                    readout.emulsionPeakValleyUncertaintyValue = 7 / 100 ∧
                      readout.highEnergyObservedRatioValue ≠
                          readout.highEnergyPredictedRatioValue ∧
                        readout.uniqueTwoComponentNeutrinoTheoryEstablished =
                          false

noncomputable def physicalWuGammaCalibrationReadout :
    PhysicalParityExperimentSourceReadout where
  source := .wuEtAl1957
  derivation := .orientedCobaltGammaCalibrationAndBetaFieldReversal
  branch := .wuGammaPolarizationCalibration
  model := physicalCobaltParityModel
  coldEquatorialGammaRateValue := 1
  coldPolarGammaRateValue := 3 / 5
  coldGammaAnisotropyValue := 2 / 5
  warmEquatorialGammaRateValue := 1
  warmPolarGammaRateValue := 1
  warmGammaAnisotropyValue := 0
  upwardFieldColdBetaRateValue := 3 / 4
  downwardFieldColdBetaRateValue := 5 / 4
  warmBetaNormalizationValue := 1
  upwardFieldWarmBetaRateValue := 1
  downwardFieldWarmBetaRateValue := 1
  unpolarizedDiskAsymmetryValue := 0
  rubbedSaltAsymmetryValue := 0
  nuclearSpinDirectionValue := 1
  initialBetaMomentumDirectionValue := 1
  reflectedBetaMomentumDirectionValue := -1
  initialSpinMomentumPseudoscalarValue := 1
  reflectedSpinMomentumPseudoscalarValue := -1
  polarizationFractionValue := 3 / 5
  betaSpeedFractionValue := 3 / 5
  signedCobaltAlphaValue := -(21 / 50)
  cobaltAlphaMagnitudeValue := 21 / 50
  cobaltBetaMagnitudeValue := 7 / 10
  roughAlphaReferenceValue := 2 / 5
  roughBetaReferenceValue := 7 / 10
  roughEstimateToleranceValue := 1 / 10
  warmupMinutesValue := 6
  gateStartMicrosecondsValue := 3 / 4
  gateEndMicrosecondsValue := 2
  gateDurationMicrosecondsValue := 5 / 4
  ordinaryElectronThresholdMevValue := 25
  highEnergyElectronThresholdMevValue := 35
  theoreticalIntrinsicAnalyzerCoefficientValue := -(1 / 3)
  muonPolarizationFractionValue := 4 / 5
  observedAnalyzerCoefficientValue := -(4 / 15)
  theoreticalForwardAngularRateValue := 2 / 3
  theoreticalBackwardAngularRateValue := 4 / 3
  observedForwardAngularRateValue := 11 / 15
  stoppedPionControlRatioValue := 989 / 1000
  stoppedPionControlUncertaintyValue := 28 / 1000
  extractedMuonGValue := 2
  extractedMuonGUncertaintyValue := 1 / 10
  detectorRotationDegreesValue := 35
  inferredPrecessionDegreesValue := 37
  highEnergyPredictedRatioValue := 5 / 2
  highEnergyObservedRatioValue := 192 / 100
  highEnergyObservedUncertaintyValue := 19 / 100
  emulsionPeakValleyRatioValue := 140 / 100
  emulsionPeakValleyUncertaintyValue := 7 / 100
  gammaAnisotropyUsedForPolarization := true
  warmupTracksPolarizationLoss := true
  polarizingFieldDirectionsCompared := true
  remanentMagnetizationAlternativeExcluded := true
  independentUnpolarizedSpecimensTested := true
  spinUnchangedUnderSpatialReflection := true
  momentumChangesSignUnderSpatialReflection := true
  roughCoefficientEstimatesQualified := true
  exactCobaltAsymmetryCoefficientEstablished := false
  chargeConjugationInferenceUsesAdditionalTheorem := true
  timeReversalExperimentCompleted := false
  delayedCoincidenceGateRetained := true
  angularFitIncludesGateAndDetectorSmearing := true
  fullMuonPolarizationEstablished := false
  exactIntrinsicAnalyzerCoefficientEstablished := false
  carbonMagneticFieldUncertaintyRetained := true
  exactMuonGEqualTwoEstablished := false
  higherPrecisionMomentExperimentCompleted := false
  uniqueTwoComponentNeutrinoTheoryEstablished := false

noncomputable def physicalWuBetaFieldReversalReadout :=
  { physicalWuGammaCalibrationReadout with
    branch := .wuBetaFieldReversalAndPseudoscalar }

noncomputable def physicalWuIndependentControlsReadout :=
  { physicalWuGammaCalibrationReadout with
    branch := .wuIndependentUnpolarizedControls }

noncomputable def physicalWuApproximateCoefficientsReadout :=
  { physicalWuGammaCalibrationReadout with
    branch := .wuApproximateAsymmetryCoefficients }

noncomputable def physicalWuDiscreteSymmetryScopeReadout :=
  { physicalWuGammaCalibrationReadout with
    branch := .wuChargeConjugationAndTimeReversalScope }

noncomputable def physicalGarwinDelayedGateReadout :=
  { physicalWuGammaCalibrationReadout with
    source := .garwinLedermanWeinrich1957
    derivation := .stoppedPionMuonPrecessionAndDelayedPositronCounting
    branch := .garwinDelayedCoincidenceGate
    model := muonParityFalsificationControlModel }

noncomputable def physicalGarwinAngularAnalyzerReadout :=
  { physicalGarwinDelayedGateReadout with
    branch := .garwinAngularAnalyzerAndPartialPolarization }

noncomputable def physicalGarwinStoppedPionControlReadout :=
  { physicalGarwinDelayedGateReadout with
    branch := .garwinStoppedPionNullControl }

noncomputable def physicalGarwinMomentReadout :=
  { physicalGarwinDelayedGateReadout with
    branch := .garwinFiniteAccuracyMomentAndPrecession }

noncomputable def physicalGarwinHighEnergyComparisonReadout :=
  { physicalGarwinDelayedGateReadout with
    branch := .garwinHighEnergyModelComparison }

noncomputable def physicalWuColdGammaAnisotropyErasedControl :=
  { physicalWuGammaCalibrationReadout with
    coldGammaAnisotropyValue := 0 }

noncomputable def physicalWuWarmGammaNullErasedControl :=
  { physicalWuGammaCalibrationReadout with
    warmGammaAnisotropyValue := 1 }

noncomputable def physicalWuBetaFieldReversalFlattenedControl :=
  { physicalWuBetaFieldReversalReadout with
    downwardFieldColdBetaRateValue := 1 }

noncomputable def physicalWuParityPseudoscalarSignErasedControl :=
  { physicalWuBetaFieldReversalReadout with
    reflectedSpinMomentumPseudoscalarValue := 1 }

noncomputable def physicalWuUnpolarizedDiskControlChanged :=
  { physicalWuIndependentControlsReadout with
    unpolarizedDiskAsymmetryValue := 1 / 10 }

noncomputable def physicalWuRubbedSaltControlChanged :=
  { physicalWuIndependentControlsReadout with
    rubbedSaltAsymmetryValue := 1 / 10 }

noncomputable def physicalWuPolarizationCoefficientRelationChangedControl :=
  { physicalWuApproximateCoefficientsReadout with
    cobaltAlphaMagnitudeValue := 2 / 5 }

noncomputable def physicalWuApproximateAlphaDeclaredExactControl :=
  { physicalWuApproximateCoefficientsReadout with
    exactCobaltAsymmetryCoefficientEstablished := true }

noncomputable def physicalWuTimeReversalDeclaredDecidedControl :=
  { physicalWuDiscreteSymmetryScopeReadout with
    timeReversalExperimentCompleted := true }

noncomputable def physicalGarwinGateDurationChangedControl :=
  { physicalGarwinDelayedGateReadout with gateDurationMicrosecondsValue := 1 }

noncomputable def physicalGarwinElectronThresholdChangedControl :=
  { physicalGarwinDelayedGateReadout with
    ordinaryElectronThresholdMevValue := 35 }

noncomputable def physicalGarwinTheoreticalAngularSignReversedControl :=
  { physicalGarwinAngularAnalyzerReadout with
    theoreticalIntrinsicAnalyzerCoefficientValue := 1 / 3 }

noncomputable def physicalGarwinFullPolarizationDeclaredEstablishedControl :=
  { physicalGarwinAngularAnalyzerReadout with
    fullMuonPolarizationEstablished := true }

noncomputable def physicalGarwinIntrinsicCoefficientDeclaredExactControl :=
  { physicalGarwinAngularAnalyzerReadout with
    exactIntrinsicAnalyzerCoefficientEstablished := true }

noncomputable def physicalGarwinStoppedPionNullRatioChangedControl :=
  { physicalGarwinStoppedPionControlReadout with
    stoppedPionControlRatioValue := 9 / 10 }

noncomputable def physicalGarwinMomentUncertaintyErasedControl :=
  { physicalGarwinMomentReadout with extractedMuonGUncertaintyValue := 0 }

noncomputable def physicalGarwinExactGDeclaredEstablishedControl :=
  { physicalGarwinMomentReadout with exactMuonGEqualTwoEstablished := true }

noncomputable def physicalGarwinFuturePrecisionDeclaredCompletedControl :=
  { physicalGarwinMomentReadout with
    higherPrecisionMomentExperimentCompleted := true }

noncomputable def physicalGarwinHighEnergyThresholdChangedControl :=
  { physicalGarwinHighEnergyComparisonReadout with
    highEnergyElectronThresholdMevValue := 25 }

noncomputable def physicalGarwinNeutrinoTheoryDeclaredUniqueControl :=
  { physicalGarwinHighEnergyComparisonReadout with
    uniqueTwoComponentNeutrinoTheoryEstablished := true }

def physicalParityExperimentPossibility :
    PossibilityStatusContext
      PhysicalParityExperimentScopeClaim PhysicalParityExperimentSource where
  consideredPossibleAt
    | .higherPrecisionMuonMomentExperimentMayBePerformed,
        .garwinLedermanWeinrich1957 => True
    | _, _ => False

def physicalParityExperimentEstablishment :
    EstablishmentStatusContext
      PhysicalParityExperimentScopeClaim PhysicalParityExperimentSource where
  establishedAt
    | .wuOrientedCobaltParityViolation, .wuEtAl1957 => True
    | .wuConditionalChargeConjugationInference, .wuEtAl1957 => True
    | .garwinStoppedMuonParityViolation,
        .garwinLedermanWeinrich1957 => True
    | .garwinFiniteAccuracyMagneticMoment,
        .garwinLedermanWeinrich1957 => True
    | _, _ => False

theorem physical_wu_gamma_calibration_and_beta_field_reversal_are_distinct :
    PhysicalWuGammaPolarizationCalibrationAt physicalWuGammaCalibrationReadout ∧
      PhysicalWuBetaFieldReversalAndPseudoscalarAt
          physicalWuBetaFieldReversalReadout ∧
        physicalWuBetaFieldReversalReadout.reflectedSpinMomentumPseudoscalarValue =
          -1 := by
  norm_num [PhysicalWuGammaPolarizationCalibrationAt,
    PhysicalWuBetaFieldReversalAndPseudoscalarAt,
    physicalWuGammaCalibrationReadout, physicalWuBetaFieldReversalReadout]

theorem physical_wu_unpolarized_controls_and_rough_coefficients_are_independent :
    PhysicalWuIndependentUnpolarizedControlsAt physicalWuIndependentControlsReadout ∧
      PhysicalWuApproximateAsymmetryCoefficientsAt
          physicalWuApproximateCoefficientsReadout ∧
        physicalWuApproximateCoefficientsReadout.signedCobaltAlphaValue < 0 := by
  norm_num [PhysicalWuIndependentUnpolarizedControlsAt,
    PhysicalWuApproximateAsymmetryCoefficientsAt,
    physicalWuIndependentControlsReadout,
    physicalWuApproximateCoefficientsReadout,
    physicalWuGammaCalibrationReadout, abs_of_pos]

theorem physical_garwin_delayed_gate_retains_microsecond_window_and_energy_threshold :
    PhysicalGarwinDelayedCoincidenceGateAt physicalGarwinDelayedGateReadout ∧
      physicalGarwinDelayedGateReadout.gateDurationMicrosecondsValue =
        5 / 4 := by
  norm_num [PhysicalGarwinDelayedCoincidenceGateAt,
    physicalGarwinDelayedGateReadout, physicalWuGammaCalibrationReadout]

theorem physical_garwin_angular_curve_distinguishes_partial_polarization_from_intrinsic_asymmetry :
    PhysicalGarwinAngularAnalyzerAndPartialPolarizationAt
        physicalGarwinAngularAnalyzerReadout ∧
      physicalGarwinAngularAnalyzerReadout.observedAnalyzerCoefficientValue ≠
        physicalGarwinAngularAnalyzerReadout.theoreticalIntrinsicAnalyzerCoefficientValue := by
  norm_num [PhysicalGarwinAngularAnalyzerAndPartialPolarizationAt,
    physicalGarwinAngularAnalyzerReadout,
    physicalGarwinDelayedGateReadout, physicalWuGammaCalibrationReadout]

theorem physical_garwin_stopped_pion_null_and_finite_accuracy_moment_are_distinct :
    PhysicalGarwinStoppedPionNullControlAt
        physicalGarwinStoppedPionControlReadout ∧
      PhysicalGarwinFiniteAccuracyMomentAndPrecessionAt
          physicalGarwinMomentReadout ∧
        physicalGarwinMomentReadout.extractedMuonGUncertaintyValue =
          1 / 10 := by
  norm_num [PhysicalGarwinStoppedPionNullControlAt,
    PhysicalGarwinFiniteAccuracyMomentAndPrecessionAt,
    physicalGarwinStoppedPionControlReadout,
    physicalGarwinMomentReadout,
    physicalGarwinDelayedGateReadout,
    physicalWuGammaCalibrationReadout, abs_of_neg]

theorem physical_garwin_high_energy_ratio_does_not_equal_two_component_prediction :
    PhysicalGarwinHighEnergyModelComparisonAt
        physicalGarwinHighEnergyComparisonReadout ∧
      physicalGarwinHighEnergyComparisonReadout.highEnergyObservedRatioValue <
        physicalGarwinHighEnergyComparisonReadout.highEnergyPredictedRatioValue := by
  norm_num [PhysicalGarwinHighEnergyModelComparisonAt,
    physicalGarwinHighEnergyComparisonReadout,
    physicalGarwinDelayedGateReadout, physicalWuGammaCalibrationReadout]

theorem wu_gamma_anisotropy_warm_null_beta_reversal_and_parity_pseudoscalar_are_independent :
    PhysicalWuGammaPolarizationCalibrationAt physicalWuGammaCalibrationReadout ∧
      ¬PhysicalWuGammaPolarizationCalibrationAt
          physicalWuColdGammaAnisotropyErasedControl ∧
        ¬PhysicalWuGammaPolarizationCalibrationAt
            physicalWuWarmGammaNullErasedControl ∧
          PhysicalWuBetaFieldReversalAndPseudoscalarAt
              physicalWuBetaFieldReversalReadout ∧
            ¬PhysicalWuBetaFieldReversalAndPseudoscalarAt
                physicalWuBetaFieldReversalFlattenedControl ∧
              ¬PhysicalWuBetaFieldReversalAndPseudoscalarAt
                  physicalWuParityPseudoscalarSignErasedControl := by
  norm_num [PhysicalWuGammaPolarizationCalibrationAt,
    PhysicalWuBetaFieldReversalAndPseudoscalarAt,
    physicalWuColdGammaAnisotropyErasedControl,
    physicalWuWarmGammaNullErasedControl,
    physicalWuBetaFieldReversalFlattenedControl,
    physicalWuParityPseudoscalarSignErasedControl,
    physicalWuBetaFieldReversalReadout,
    physicalWuGammaCalibrationReadout]

theorem wu_unpolarized_controls_rough_coefficients_and_time_reversal_scope_are_independent :
    PhysicalWuIndependentUnpolarizedControlsAt physicalWuIndependentControlsReadout ∧
      ¬PhysicalWuIndependentUnpolarizedControlsAt
          physicalWuUnpolarizedDiskControlChanged ∧
        ¬PhysicalWuIndependentUnpolarizedControlsAt
            physicalWuRubbedSaltControlChanged ∧
          PhysicalWuApproximateAsymmetryCoefficientsAt
              physicalWuApproximateCoefficientsReadout ∧
            ¬PhysicalWuApproximateAsymmetryCoefficientsAt
                physicalWuPolarizationCoefficientRelationChangedControl ∧
              ¬PhysicalWuApproximateAsymmetryCoefficientsAt
                  physicalWuApproximateAlphaDeclaredExactControl ∧
                PhysicalWuChargeConjugationAndTimeReversalScopeAt
                    physicalWuDiscreteSymmetryScopeReadout ∧
                  ¬PhysicalWuChargeConjugationAndTimeReversalScopeAt
                      physicalWuTimeReversalDeclaredDecidedControl := by
  norm_num [PhysicalWuIndependentUnpolarizedControlsAt,
    PhysicalWuApproximateAsymmetryCoefficientsAt,
    PhysicalWuChargeConjugationAndTimeReversalScopeAt,
    physicalWuUnpolarizedDiskControlChanged,
    physicalWuRubbedSaltControlChanged,
    physicalWuPolarizationCoefficientRelationChangedControl,
    physicalWuApproximateAlphaDeclaredExactControl,
    physicalWuTimeReversalDeclaredDecidedControl,
    physicalWuIndependentControlsReadout,
    physicalWuApproximateCoefficientsReadout,
    physicalWuDiscreteSymmetryScopeReadout,
    physicalWuGammaCalibrationReadout, abs_of_pos]

theorem garwin_gate_threshold_angular_sign_and_unknown_polarization_are_independent :
    PhysicalGarwinDelayedCoincidenceGateAt physicalGarwinDelayedGateReadout ∧
      ¬PhysicalGarwinDelayedCoincidenceGateAt
          physicalGarwinGateDurationChangedControl ∧
        ¬PhysicalGarwinDelayedCoincidenceGateAt
            physicalGarwinElectronThresholdChangedControl ∧
          PhysicalGarwinAngularAnalyzerAndPartialPolarizationAt
              physicalGarwinAngularAnalyzerReadout ∧
            ¬PhysicalGarwinAngularAnalyzerAndPartialPolarizationAt
                physicalGarwinTheoreticalAngularSignReversedControl ∧
              ¬PhysicalGarwinAngularAnalyzerAndPartialPolarizationAt
                  physicalGarwinFullPolarizationDeclaredEstablishedControl ∧
                ¬PhysicalGarwinAngularAnalyzerAndPartialPolarizationAt
                    physicalGarwinIntrinsicCoefficientDeclaredExactControl := by
  norm_num [PhysicalGarwinDelayedCoincidenceGateAt,
    PhysicalGarwinAngularAnalyzerAndPartialPolarizationAt,
    physicalGarwinGateDurationChangedControl,
    physicalGarwinElectronThresholdChangedControl,
    physicalGarwinTheoreticalAngularSignReversedControl,
    physicalGarwinFullPolarizationDeclaredEstablishedControl,
    physicalGarwinIntrinsicCoefficientDeclaredExactControl,
    physicalGarwinAngularAnalyzerReadout,
    physicalGarwinDelayedGateReadout, physicalWuGammaCalibrationReadout]

theorem garwin_null_control_moment_error_precession_and_future_precision_are_independent :
    PhysicalGarwinStoppedPionNullControlAt
        physicalGarwinStoppedPionControlReadout ∧
      ¬PhysicalGarwinStoppedPionNullControlAt
          physicalGarwinStoppedPionNullRatioChangedControl ∧
        PhysicalGarwinFiniteAccuracyMomentAndPrecessionAt
            physicalGarwinMomentReadout ∧
          ¬PhysicalGarwinFiniteAccuracyMomentAndPrecessionAt
              physicalGarwinMomentUncertaintyErasedControl ∧
            ¬PhysicalGarwinFiniteAccuracyMomentAndPrecessionAt
                physicalGarwinExactGDeclaredEstablishedControl ∧
              ¬PhysicalGarwinFiniteAccuracyMomentAndPrecessionAt
                  physicalGarwinFuturePrecisionDeclaredCompletedControl := by
  norm_num [PhysicalGarwinStoppedPionNullControlAt,
    PhysicalGarwinFiniteAccuracyMomentAndPrecessionAt,
    physicalGarwinStoppedPionNullRatioChangedControl,
    physicalGarwinMomentUncertaintyErasedControl,
    physicalGarwinExactGDeclaredEstablishedControl,
    physicalGarwinFuturePrecisionDeclaredCompletedControl,
    physicalGarwinStoppedPionControlReadout,
    physicalGarwinMomentReadout,
    physicalGarwinDelayedGateReadout,
    physicalWuGammaCalibrationReadout, abs_of_neg]

theorem garwin_energy_threshold_model_prediction_and_unique_theory_scope_are_independent :
    PhysicalGarwinHighEnergyModelComparisonAt
        physicalGarwinHighEnergyComparisonReadout ∧
      ¬PhysicalGarwinHighEnergyModelComparisonAt
          physicalGarwinHighEnergyThresholdChangedControl ∧
        ¬PhysicalGarwinHighEnergyModelComparisonAt
            physicalGarwinNeutrinoTheoryDeclaredUniqueControl := by
  norm_num [PhysicalGarwinHighEnergyModelComparisonAt,
    physicalGarwinHighEnergyThresholdChangedControl,
    physicalGarwinNeutrinoTheoryDeclaredUniqueControl,
    physicalGarwinHighEnergyComparisonReadout,
    physicalGarwinDelayedGateReadout, physicalWuGammaCalibrationReadout]

theorem parity_experiment_source_overclaims_remain_epistemically_unestablished :
    ¬physicalParityExperimentEstablishment.establishedAt
        .wuExactAsymmetryCoefficientEstablished .wuEtAl1957 ∧
      ¬physicalParityExperimentEstablishment.establishedAt
          .wuTimeReversalAlreadyDecided .wuEtAl1957 ∧
        ¬physicalParityExperimentEstablishment.establishedAt
            .garwinPerfectMuonPolarizationEstablished
              .garwinLedermanWeinrich1957 ∧
          ¬physicalParityExperimentEstablishment.establishedAt
              .garwinExactGEqualTwoEstablished
                .garwinLedermanWeinrich1957 ∧
            ¬physicalParityExperimentEstablishment.establishedAt
                .garwinFuturePrecisionExperimentAlreadyPerformed
                  .garwinLedermanWeinrich1957 ∧
              ¬physicalParityExperimentEstablishment.establishedAt
                  .oneAngularFitUniquelySelectsNeutrinoTheory
                    .garwinLedermanWeinrich1957 ∧
                physicalParityExperimentPossibility.TentativeAt
                  physicalParityExperimentEstablishment
                    .higherPrecisionMuonMomentExperimentMayBePerformed
                      .garwinLedermanWeinrich1957 := by
  simp [physicalParityExperimentPossibility,
    physicalParityExperimentEstablishment,
    PossibilityStatusContext.TentativeAt]

theorem
    parity_experiment_sources_distinguish_cobalt_gamma_beta_controls_muon_gates_precession_and_scope :
    PhysicalWuGammaPolarizationCalibrationAt physicalWuGammaCalibrationReadout ∧
      PhysicalWuBetaFieldReversalAndPseudoscalarAt
          physicalWuBetaFieldReversalReadout ∧
        PhysicalWuIndependentUnpolarizedControlsAt
            physicalWuIndependentControlsReadout ∧
          PhysicalWuApproximateAsymmetryCoefficientsAt
              physicalWuApproximateCoefficientsReadout ∧
            PhysicalWuChargeConjugationAndTimeReversalScopeAt
                physicalWuDiscreteSymmetryScopeReadout ∧
              PhysicalGarwinDelayedCoincidenceGateAt
                  physicalGarwinDelayedGateReadout ∧
                PhysicalGarwinAngularAnalyzerAndPartialPolarizationAt
                    physicalGarwinAngularAnalyzerReadout ∧
                  PhysicalGarwinStoppedPionNullControlAt
                      physicalGarwinStoppedPionControlReadout ∧
                    PhysicalGarwinFiniteAccuracyMomentAndPrecessionAt
                        physicalGarwinMomentReadout ∧
                      PhysicalGarwinHighEnergyModelComparisonAt
                          physicalGarwinHighEnergyComparisonReadout ∧
                        physicalWuGammaCalibrationReadout.source ≠
                            physicalGarwinDelayedGateReadout.source ∧
                          ¬physicalParityExperimentEstablishment.establishedAt
                              .garwinExactGEqualTwoEstablished
                                .garwinLedermanWeinrich1957 := by
  refine ⟨physical_wu_gamma_calibration_and_beta_field_reversal_are_distinct.1,
    physical_wu_gamma_calibration_and_beta_field_reversal_are_distinct.2.1,
    physical_wu_unpolarized_controls_and_rough_coefficients_are_independent.1,
    physical_wu_unpolarized_controls_and_rough_coefficients_are_independent.2.1,
    wu_unpolarized_controls_rough_coefficients_and_time_reversal_scope_are_independent.2.2.2.2.2.2.1,
    physical_garwin_delayed_gate_retains_microsecond_window_and_energy_threshold.1,
    physical_garwin_angular_curve_distinguishes_partial_polarization_from_intrinsic_asymmetry.1,
    physical_garwin_stopped_pion_null_and_finite_accuracy_moment_are_distinct.1,
    physical_garwin_stopped_pion_null_and_finite_accuracy_moment_are_distinct.2.1,
    physical_garwin_high_energy_ratio_does_not_equal_two_component_prediction.1,
    ?_, parity_experiment_source_overclaims_remain_epistemically_unestablished.2.2.2.1⟩
  decide

end ControlledSymmetryFalsificationCountermodels


/-!
## Finite Rate Records and Symmetry Tests

Wu et al., journal p. 1414, Fig. 2 and control discussion; Garwin et al.,
journal p. 1416, Fig. 2 and the stopped-pion ratio 0.989 with error 0.028.
Reported counts, physical mean rates, and selected error controls are
distinct. The bounds below are explicit hypotheses, not probability-one
consequences of error bars or a reconstructed historical confidence test.
-/
namespace RateRecordInference

set_option backward.isDefEq.respectTransparency false

open PhysicsLogic.Philosophy.Measurement
open scoped BigOperators

structure ErrorBudget where
  forward : Real
  reflected : Real

structure Configuration where
  forwardMean : Real
  reflectedMean : Real
  forwardError : Real
  reflectedError : Real

def Configuration.contrast (configuration : Configuration) : Real :=
  configuration.reflectedMean - configuration.forwardMean

def records (budget : ErrorBudget) :
    RecordAccessContext Configuration Unit (Real × Real) Real where
  admissible := fun configuration =>
    0 ≤ configuration.forwardMean ∧ 0 ≤ configuration.reflectedMean ∧
      |configuration.forwardError| ≤ budget.forward ∧
      |configuration.reflectedError| ≤ budget.reflected
  recordAt := fun _ configuration =>
    (configuration.forwardMean + configuration.forwardError,
      configuration.reflectedMean + configuration.reflectedError)
  valueAt := Configuration.contrast

def NonvacuousRateSeparationAt (budget : ErrorBudget) (readout : Real × Real) : Prop :=
  (records budget).RecordConstrainsValueAt () readout (fun contrast => contrast ≠ 0)

theorem a_compatible_record_bounds_the_actual_mean_contrast
    (budget : ErrorBudget) (readout : Real × Real) (configuration : Configuration)
    (compatible : (records budget).RecordFiberAt () readout configuration) :
    readout.2 - readout.1 - (budget.forward + budget.reflected) ≤ configuration.contrast ∧
      configuration.contrast ≤ readout.2 - readout.1 + (budget.forward + budget.reflected) := by
  have forwardError := abs_le.mp compatible.1.2.2.1
  have reflectedError := abs_le.mp compatible.1.2.2.2
  have forwardRecord := congrArg Prod.fst compatible.2
  have reflectedRecord := congrArg Prod.snd compatible.2
  dsimp [records] at forwardRecord reflectedRecord
  dsimp [Configuration.contrast]
  constructor <;> linarith

theorem a_separated_inhabited_record_excludes_equal_mean_rates
    (budget : ErrorBudget) (readout : Real × Real)
    (realized : ∃ configuration, (records budget).RecordFiberAt () readout configuration)
    (separated : budget.forward + budget.reflected < |readout.2 - readout.1|) :
    NonvacuousRateSeparationAt budget readout := by
  refine ⟨realized, ?_⟩
  intro configuration compatible zero
  have bounds := a_compatible_record_bounds_the_actual_mean_contrast budget readout configuration compatible
  change configuration.contrast = 0 at zero
  rw [zero] at bounds
  have within : |readout.2 - readout.1| ≤ budget.forward + budget.reflected :=
    abs_le.mpr ⟨by linarith [bounds.2], by linarith [bounds.1]⟩
  exact (not_lt_of_ge within) separated


/-- Separated calibrated means distinguish the physical rate values
themselves; injectivity of the numerical encoding is unnecessary. -/
theorem a_separated_record_distinguishes_the_bound_physical_rates
    {Value : Type*} (encode : Value → Real) (forward reflected : Value)
    (budget : ErrorBudget) (readout : Real × Real) (configuration : Configuration)
    (separation : NonvacuousRateSeparationAt budget readout)
    (compatible : (records budget).RecordFiberAt () readout configuration)
    (forwardMean : configuration.forwardMean = encode forward)
    (reflectedMean : configuration.reflectedMean = encode reflected) :
    forward ≠ reflected := by
  have nonzero := (records budget).record_constraint_holds_on_compatible_configuration
    () readout (fun contrast => contrast ≠ 0) separation configuration compatible
  intro equalRates
  apply nonzero
  change configuration.reflectedMean - configuration.forwardMean = 0
  rw [forwardMean, reflectedMean, equalRates, sub_self]


theorem a_separated_record_refutes_the_selected_observable_invariance
    {Transformation Law State Observable Value Regime : Type*}
    (symmetry : PhysicalSymmetryContext Transformation Law State Observable Value Regime)
    (encode : Value → Real) (transformation : Transformation) (observable : Observable)
    (forward reflected : State) (budget : ErrorBudget) (readout : Real × Real)
    (configuration : Configuration)
    (separation : NonvacuousRateSeparationAt budget readout)
    (compatible : (records budget).RecordFiberAt () readout configuration)
    (forwardMean : configuration.forwardMean = encode (symmetry.observableValue observable forward))
    (reflectedMean : configuration.reflectedMean = encode (symmetry.observableValue observable reflected))
    (transforms : symmetry.stateTransformsTo transformation forward reflected) :
    ¬symmetry.ObservableInvariant transformation observable := by
  have nonzero := (records budget).record_constraint_holds_on_compatible_configuration
    () readout (fun contrast => contrast ≠ 0) separation configuration compatible
  intro invariant
  have equalMeans := congrArg encode (invariant forward reflected transforms)
  rw [← forwardMean, ← reflectedMean] at equalMeans
  apply nonzero
  change configuration.reflectedMean - configuration.forwardMean = 0
  rw [equalMeans, sub_self]

namespace Countermodels

noncomputable section

def fluctuationBudget : ErrorBudget := ⟨1 / 2, 1 / 2⟩
def equalMeansWithFluctuation : Configuration := ⟨1 / 2, 1 / 2, 1 / 2, -1 / 2⟩

theorem unequal_recorded_rates_can_have_equal_physical_means :
    (records fluctuationBudget).RecordFiberAt () (1, 0) equalMeansWithFluctuation ∧
      (1 : Real) ≠ 0 ∧ equalMeansWithFluctuation.contrast = 0 ∧
      ¬NonvacuousRateSeparationAt fluctuationBudget (1, 0) := by
  have compatible : (records fluctuationBudget).RecordFiberAt () (1, 0) equalMeansWithFluctuation := by
    norm_num [RecordAccessContext.RecordFiberAt, records, fluctuationBudget, equalMeansWithFluctuation]
  refine ⟨compatible, by norm_num, by norm_num [Configuration.contrast, equalMeansWithFluctuation], ?_⟩
  intro separation
  have nonzero := (records fluctuationBudget).record_constraint_holds_on_compatible_configuration
    () (1, 0) (fun contrast => contrast ≠ 0) separation equalMeansWithFluctuation compatible
  norm_num [records, Configuration.contrast, equalMeansWithFluctuation] at nonzero

def fairPairWeight (_sample : Bool × Bool) : Real := 1 / 4
def reflectedSample (sample : Bool × Bool) : Bool × Bool := (!sample.1, !sample.2)
def empiricalContrast (sample : Bool × Bool) : Real :=
  ((if sample.1 then 1 else -1) + (if sample.2 then 1 else -1)) / 2

theorem a_normalized_reflection_symmetric_sampling_law_allows_an_asymmetric_record :
    (∀ sample, 0 ≤ fairPairWeight sample) ∧
      (∑ sample, fairPairWeight sample) = 1 ∧
      (∀ sample, fairPairWeight (reflectedSample sample) = fairPairWeight sample) ∧
      (∑ sample, fairPairWeight sample * empiricalContrast sample) = 0 ∧
      fairPairWeight (true, true) = 1 / 4 ∧ empiricalContrast (true, true) = 1 := by
  norm_num [fairPairWeight, empiricalContrast, Fintype.sum_prod_type, Fintype.sum_bool]

def tightBudget : ErrorBudget := ⟨1 / 10, 1 / 10⟩

def differentSystemRecord : Configuration := ⟨2, 3, 0, 0⟩

def flatAngularLaw : PhysicalSymmetryContext Unit Unit Bool Unit Real Unit where
  lawInvariantUnder := fun _ _ => True
  stateTransformsTo := fun _ initial final => final = !initial
  observableValue := fun _ _ => 2
  physicallyAdmissible := fun _ _ => True
  physicalTransformation := fun _ => True

theorem a_separated_record_does_not_calibrate_an_unrelated_angular_law :
    NonvacuousRateSeparationAt ⟨0, 0⟩ (2, 3) ∧
      flatAngularLaw.PhysicalSymmetry () () ∧
      flatAngularLaw.ObservableInvariant () () ∧
      ¬(differentSystemRecord.forwardMean = flatAngularLaw.observableValue () false ∧
        differentSystemRecord.reflectedMean = flatAngularLaw.observableValue () true) := by
  have compatible : (records ⟨0, 0⟩).RecordFiberAt () (2, 3) differentSystemRecord := by
    norm_num [RecordAccessContext.RecordFiberAt, records, differentSystemRecord]
  refine ⟨a_separated_inhabited_record_excludes_equal_mean_rates _ _ ⟨_, compatible⟩ (by norm_num),
    ⟨trivial, trivial⟩, ?_, ?_⟩
  · intro initial final _transforms
    rfl
  · norm_num [differentSystemRecord, flatAngularLaw]


def firstSeparated : Configuration := ⟨1, 2, 1 / 10, -1 / 10⟩
def secondSeparated : Configuration := ⟨6 / 5, 9 / 5, -1 / 10, 1 / 10⟩

theorem a_separated_record_need_not_identify_the_exact_mean_contrast :
    NonvacuousRateSeparationAt tightBudget (11 / 10, 19 / 10) ∧
      ¬∃ value, (records tightBudget).RecordDeterminesValueAt () (11 / 10, 19 / 10) value := by
  have first : (records tightBudget).RecordFiberAt () (11 / 10, 19 / 10) firstSeparated := by
    norm_num [RecordAccessContext.RecordFiberAt, records, tightBudget, firstSeparated]
  have second : (records tightBudget).RecordFiberAt () (11 / 10, 19 / 10) secondSeparated := by
    norm_num [RecordAccessContext.RecordFiberAt, records, tightBudget, secondSeparated]
  constructor
  · exact a_separated_inhabited_record_excludes_equal_mean_rates tightBudget _ ⟨_, first⟩ (by
      norm_num [tightBudget])
  · have noExact := (records tightBudget).ambiguous_record_does_not_determine_a_value
      () firstSeparated secondSeparated first.1 second.1 (first.2.trans second.2.symm) (by
        norm_num [records, Configuration.contrast, firstSeparated, secondSeparated])
    rw [first.2] at noExact
    exact noExact

end
end Countermodels
end RateRecordInference

end PhysicsLogic.Framework
