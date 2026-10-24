import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ComputationalEvidence
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Tactic.NormNum

/-!
# Validated Numerical Prediction

Fermi-Pasta-Ulam 1955, Zabusky-Kruskal 1965, and Creutz 1980 independently
use the same narrow inference. A finite numerical run is valid in a declared
regime, a selected observable or evaluation criterion is fixed for that run,
explicit checks validate the numerical protocol, and a separate
interpretation bridge makes the run reliable for that selection. A paper-
local calculation then supplies the selected reported value and a separate
bridge identifies that result as a prediction.
The proof-free calculation model retains the exact proposition-valued
relations that give the selected system, run, regime, observable, and value
their paper-local meaning. The established result retains the exact selected
setup and direct protocol, validation, reliability, calculation,
representation, and prediction outputs. The implication-valued route is
reconstructible from those outputs.

The generic route does not supply discretization, convergence, truncation
error, Monte Carlo sampling, conserved quantities, finite-size scaling,
recurrence, continuum limits, or empirical support. Source-grounded
countermodels separately retain the distinct finite-chain, periodic-KdV, and
SU(2) heat-bath protocols without identifying their observables or upgrading
finite evidence to exact recurrence, thermalization exclusion, or continuum
confinement. No validated run transfers automatically to another run,
observable, or regime.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.Representation
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ComputationalEvidence
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uSystem uRun uRegime uObservable uValue uTheory uWorld uDerivation

/--
A selected numerical calculation is proof-free data. Besides its five
physical indices, it retains exactly the proposition-valued relations used by
the shared route. It contains no validation proof, reliability proof,
prediction proof, or physical interpretation.
-/
structure ValidatedNumericalCalculationModel
    (System : Type uSystem)
    (Run : Type uRun)
    (Regime : Type uRegime)
    (Observable : Type uObservable)
    (Value : Type uValue) where
  system : System
  run : Run
  regime : Regime
  observable : Observable
  reportedValue : Value
  validAt : (System × Run) → Regime → Prop
  observableIn : Observable → Regime → Prop
  predicts : (System × Run) → Observable → Value → Prop
  observableSelectedAt :
    Observable → System → Run → Regime → Prop
  numericalProtocolAt : System → Run → Regime → Prop
  validationChecksPassAt : System → Run → Regime → Prop
  reliableForObservableAt :
    System → Run → Observable → Regime → Prop
  numericalCalculationAt :
    System → Run → Observable → Value → Regime → Prop
  numericalResultRepresentsPredictionAt :
    System → Run → Observable → Value → Regime → Prop

/--
Proof-free constraint selecting one exact numerical calculation. It stores no
validation, reliability, calculation, representation, or prediction proof.
-/
structure ValidatedNumericalPredictionConstraint
    (System : Type uSystem)
    (Run : Type uRun)
    (Regime : Type uRegime)
    (Observable : Type uObservable)
    (Value : Type uValue) where
  calculation :
    ValidatedNumericalCalculationModel
      System Run Regime Observable Value

/--
Source-sensitive constraint pairing the selected numerical calculation with
one typed paper-local derivation and its proposition-valued realization
relation. It contains no proof that either obtains.
-/
structure ValidatedNumericalPredictionDerivationConstraint
    (System : Type uSystem)
    (Run : Type uRun)
    (Regime : Type uRegime)
    (Observable : Type uObservable)
    (Value : Type uValue)
    (Derivation : Type uDerivation) where
  numericalConstraint :
    ValidatedNumericalPredictionConstraint
      System Run Regime Observable Value
  sourceDerivation : Derivation
  derivationObtains : Derivation → Prop

/--
The situated numerical prediction explained by the shared route. The five
selected indices are retained, while the protocol and validation derivation
that make the reported value trustworthy remain outside the phenomenon data.
-/
structure ValidatedNumericalPredictionPhenomenon
    (System : Type uSystem)
    (Run : Type uRun)
    (Regime : Type uRegime)
    (Observable : Type uObservable)
    (Value : Type uValue) where
  system : System
  run : Run
  regime : Regime
  observable : Observable
  reportedValue : Value

/-- The theory using a numerical calculation is distinct from that calculation. -/
structure ValidatedNumericalTheory
    (Theory : Type uTheory)
    (System : Type uSystem)
    (Run : Type uRun)
    (Regime : Type uRegime)
    (Observable : Type uObservable)
    (Value : Type uValue) where
  theory : Theory
  calculation :
    ValidatedNumericalCalculationModel
      System Run Regime Observable Value

/-- The represented physical system is distinct from model and theory. -/
structure ValidatedNumericalWorld
    (World : Type uWorld)
    (System : Type uSystem)
    (Run : Type uRun)
    (Regime : Type uRegime)
    (Observable : Type uObservable)
    (Value : Type uValue) where
  world : World
  calculation :
    ValidatedNumericalCalculationModel
      System Run Regime Observable Value

inductive ValidatedNumericalClaim where
  | selectedValidatedNumericalSemantics
  | selectedNumericalSetup
  | numericalProtocol
  | validationCalculation
  | validationInterpretationBridge
  | predictionCalculation
  | predictionInterpretationBridge
  | validationChecksPass
  | reliableForObservable
  | numericalCalculation
  | resultRepresentsPrediction
  | reportedValueIsPredicted
  | establishedValidatedNumericalPrediction

/-- The aggregate validation suite declared by the technical route. -/
inductive ValidatedNumericalCheck where
  | declaredValidationSuite
deriving DecidableEq, Repr

/--
Paper-local interpretation of a selected finite numerical calculation.
Theory use and representation of a physical system are independent bridges.
-/
structure ValidatedNumericalInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (System : Type uSystem)
    (Run : Type uRun)
    (Regime : Type uRegime)
    (Observable : Type uObservable)
    (Value : Type uValue) where
  theoryUsesValidatedNumericalModel :
    Theory →
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value →
      Prop
  validatedNumericalModelRepresentsWorld :
    ValidatedNumericalCalculationModel
        System Run Regime Observable Value →
      World → Prop
  theoryClaim :
    Theory →
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value →
      ValidatedNumericalClaim → Prop
  physicalClaim :
    World →
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value →
      ValidatedNumericalClaim → Prop

def validatedNumericalTheoryAt
    {Theory : Type uTheory}
    {System : Type uSystem}
    {Run : Type uRun}
    {Regime : Type uRegime}
    {Observable : Type uObservable}
    {Value : Type uValue}
    (theory : Theory)
    (calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value) :
    ValidatedNumericalTheory
      Theory System Run Regime Observable Value :=
  ⟨theory, calculation⟩

def validatedNumericalWorldAt
    {World : Type uWorld}
    {System : Type uSystem}
    {Run : Type uRun}
    {Regime : Type uRegime}
    {Observable : Type uObservable}
    {Value : Type uValue}
    (world : World)
    (calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value) :
    ValidatedNumericalWorld
      World System Run Regime Observable Value :=
  ⟨world, calculation⟩

structure ValidatedNumericalPredictionContext
    (System : Type uSystem) (Run : Type uRun) (Regime : Type uRegime)
    (Observable : Type uObservable) (Value : Type uValue) where
  selectedSystem : System
  selectedRun : Run
  selectedRegime : Regime
  selectedObservable : Observable
  selectedReportedValue : Value
  predictions :
    PredictionContext (System × Run) Regime Observable Value
  validity : ValidityContext (System × Run) Regime
  observableSelectedAt :
    Observable → System → Run → Regime → Prop
  numericalProtocolAt : System → Run → Regime → Prop
  validationChecksPassAt : System → Run → Regime → Prop
  reliableForObservableAt :
    System → Run → Observable → Regime → Prop
  numericalCalculationAt :
    System → Run → Observable → Value → Regime → Prop
  numericalResultRepresentsPredictionAt :
    System → Run → Observable → Value → Regime → Prop

namespace ValidatedNumericalCalculationModel

variable
  {System : Type uSystem} {Run : Type uRun} {Regime : Type uRegime}
  {Observable : Type uObservable} {Value : Type uValue}

/-- The exact proof-free constraint selected by this calculation. -/
def selectedValidatedNumericalPredictionConstraint
    (calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value) :
    ValidatedNumericalPredictionConstraint
      System Run Regime Observable Value where
  calculation := calculation

/-- The selected source-sensitive version of the numerical constraint. -/
def selectedValidatedNumericalPredictionDerivationConstraint
    (calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    ValidatedNumericalPredictionDerivationConstraint
      System Run Regime Observable Value Derivation where
  numericalConstraint :=
    calculation.selectedValidatedNumericalPredictionConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact situated prediction selected by this calculation. -/
def selectedValidatedNumericalPredictionPhenomenon
    (calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value) :
    ValidatedNumericalPredictionPhenomenon
      System Run Regime Observable Value where
  system := calculation.system
  run := calculation.run
  regime := calculation.regime
  observable := calculation.observable
  reportedValue := calculation.reportedValue

/--
The complete inhabited numerical-prediction route, stated directly on all
five selected indices and all nine retained relation families. In contrast to
the implication-valued calculation and interpretation contracts below, the
protocol, validation, reliability, selected calculation, representation, and
prediction all hold for the same reported value.
-/
def NonvacuousValidatedNumericalPredictionAt
    (calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value) : Prop :=
  calculation.validAt
      (calculation.system, calculation.run) calculation.regime ∧
    calculation.observableIn
        calculation.observable calculation.regime ∧
      calculation.observableSelectedAt
          calculation.observable calculation.system calculation.run
            calculation.regime ∧
        calculation.numericalProtocolAt
            calculation.system calculation.run calculation.regime ∧
          calculation.validationChecksPassAt
              calculation.system calculation.run calculation.regime ∧
            calculation.reliableForObservableAt
                calculation.system calculation.run calculation.observable
                  calculation.regime ∧
              calculation.numericalCalculationAt
                  calculation.system calculation.run calculation.observable
                    calculation.reportedValue calculation.regime ∧
                calculation.numericalResultRepresentsPredictionAt
                    calculation.system calculation.run calculation.observable
                      calculation.reportedValue calculation.regime ∧
                  calculation.predicts
                    (calculation.system, calculation.run)
                      calculation.observable calculation.reportedValue

def NumericalPredictionSetup
    (calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value) : Prop :=
  calculation.validAt
      (calculation.system, calculation.run) calculation.regime ∧
    calculation.observableIn
        calculation.observable calculation.regime ∧
      calculation.observableSelectedAt
        calculation.observable calculation.system calculation.run
          calculation.regime

def ValidationCalculation
    (calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value) : Prop :=
  calculation.numericalProtocolAt
      calculation.system calculation.run calculation.regime →
    calculation.validationChecksPassAt
      calculation.system calculation.run calculation.regime

def ValidationInterpretationBridge
    (calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value) : Prop :=
  calculation.numericalProtocolAt
      calculation.system calculation.run calculation.regime →
    calculation.validationChecksPassAt
        calculation.system calculation.run calculation.regime →
      calculation.reliableForObservableAt
        calculation.system calculation.run calculation.observable
          calculation.regime

def PredictionCalculation
    (calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value) : Prop :=
  calculation.reliableForObservableAt
      calculation.system calculation.run calculation.observable
        calculation.regime →
    calculation.numericalCalculationAt
        calculation.system calculation.run calculation.observable
          calculation.reportedValue calculation.regime ∧
      calculation.numericalResultRepresentsPredictionAt
        calculation.system calculation.run calculation.observable
          calculation.reportedValue calculation.regime

def PredictionInterpretationBridge
    (calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value) : Prop :=
  calculation.numericalCalculationAt
      calculation.system calculation.run calculation.observable
        calculation.reportedValue calculation.regime →
    calculation.numericalResultRepresentsPredictionAt
        calculation.system calculation.run calculation.observable
          calculation.reportedValue calculation.regime →
      calculation.predicts
        (calculation.system, calculation.run)
          calculation.observable calculation.reportedValue

def TechnicalRouteApplicable
    (calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value) : Prop :=
  calculation.NumericalPredictionSetup ∧
    calculation.numericalProtocolAt
        calculation.system calculation.run calculation.regime ∧
      calculation.ValidationCalculation ∧
        calculation.ValidationInterpretationBridge ∧
          calculation.PredictionCalculation ∧
            calculation.PredictionInterpretationBridge

def SelectedNumericalResult
    (calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value) : Prop :=
  calculation.numericalCalculationAt
      calculation.system calculation.run calculation.observable
        calculation.reportedValue calculation.regime ∧
    calculation.numericalResultRepresentsPredictionAt
        calculation.system calculation.run calculation.observable
          calculation.reportedValue calculation.regime ∧
      calculation.predicts
        (calculation.system, calculation.run)
          calculation.observable calculation.reportedValue

end ValidatedNumericalCalculationModel

namespace ValidatedNumericalPredictionContext

variable
  {System : Type uSystem} {Run : Type uRun} {Regime : Type uRegime}
  {Observable : Type uObservable} {Value : Type uValue}
  (context :
    ValidatedNumericalPredictionContext
      System Run Regime Observable Value)

def calculationModelAt
    (system : System)
    (run : Run)
    (regime : Regime)
    (observable : Observable)
    (reportedValue : Value) :
    ValidatedNumericalCalculationModel
      System Run Regime Observable Value where
  system := system
  run := run
  regime := regime
  observable := observable
  reportedValue := reportedValue
  validAt := context.validity.validAt
  observableIn := context.predictions.observableIn
  predicts := context.predictions.predicts
  observableSelectedAt := context.observableSelectedAt
  numericalProtocolAt := context.numericalProtocolAt
  validationChecksPassAt := context.validationChecksPassAt
  reliableForObservableAt := context.reliableForObservableAt
  numericalCalculationAt := context.numericalCalculationAt
  numericalResultRepresentsPredictionAt :=
    context.numericalResultRepresentsPredictionAt

/--
The unique five-index numerical calculation selected by the context.
-/
def selectedModel :
    ValidatedNumericalCalculationModel
      System Run Regime Observable Value :=
  context.calculationModelAt
    context.selectedSystem context.selectedRun context.selectedRegime
      context.selectedObservable context.selectedReportedValue

/-!
The selected calculation retains exactly the context's proposition-valued
semantics at the five indices owned by that context. A candidate calculation
cannot select itself by supplying its own indices.
-/
def SelectedValidatedNumericalSemanticsAt
    (calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value) : Prop :=
  calculation = context.selectedModel

def NumericalPredictionSetupAt
    (calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value) : Prop :=
  calculation.NumericalPredictionSetup

def ValidationCalculationAt
    (calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value) : Prop :=
  calculation.ValidationCalculation

def ValidationInterpretationBridgeAt
    (calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value) : Prop :=
  calculation.ValidationInterpretationBridge

def PredictionCalculationAt
    (calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value) : Prop :=
  calculation.PredictionCalculation

def PredictionInterpretationBridgeAt
    (calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value) : Prop :=
  calculation.PredictionInterpretationBridge

/--
The exact pre-calculation grounding boundary: selected model semantics and a
valid system/run/regime/observable setup, with no protocol or result output.
-/
def SelectedValidatedNumericalModelSetupAt
    (calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value) : Prop :=
  context.SelectedValidatedNumericalSemanticsAt calculation ∧
    calculation.NumericalPredictionSetup

def RouteApplicableAt
    (calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value) : Prop :=
  context.SelectedValidatedNumericalSemanticsAt calculation ∧
    calculation.TechnicalRouteApplicable

def EstablishedValidatedNumericalPredictionAt
    (calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value) : Prop :=
  context.SelectedValidatedNumericalModelSetupAt calculation ∧
    calculation.numericalProtocolAt
        calculation.system calculation.run calculation.regime ∧
      calculation.validationChecksPassAt
          calculation.system calculation.run calculation.regime ∧
          calculation.reliableForObservableAt
              calculation.system calculation.run calculation.observable
                calculation.regime ∧
          calculation.SelectedNumericalResult

/-!
The ordinary structural projection records the exact selected numerical
route while forgetting which paper supplied it. The source-sensitive
projection additionally retains a typed derivation. Both explain the
situated reported prediction and stop before continuum, infinite-time, or
empirical-support claims.
-/
def toStructuralExplanationContext
    (model :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value) :
    StructuralExplanationContext
      (ValidatedNumericalCalculationModel
        System Run Regime Observable Value)
      (ValidatedNumericalPredictionConstraint
        System Run Regime Observable Value)
      (ValidatedNumericalPredictionPhenomenon
        System Run Regime Observable Value)
      Unit where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedValidatedNumericalPredictionConstraint ∧
        regime = () ∧
          context.RouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon = model.selectedValidatedNumericalPredictionPhenomenon ∧
        regime = () ∧
          candidate.NonvacuousValidatedNumericalPredictionAt

def DirectStructuralValidatedNumericalPredictionExplanationAt
    (model :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedValidatedNumericalPredictionPhenomenon ()

def toSourceSensitiveStructuralExplanationContext
    (model :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) :
    StructuralExplanationContext
      (ValidatedNumericalCalculationModel
        System Run Regime Observable Value)
      (ValidatedNumericalPredictionDerivationConstraint
        System Run Regime Observable Value Derivation)
      (ValidatedNumericalPredictionPhenomenon
        System Run Regime Observable Value)
      Unit where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedValidatedNumericalPredictionDerivationConstraint
            sourceDerivation derivationObtains ∧
        regime = () ∧
          derivationObtains sourceDerivation ∧
            context.RouteApplicableAt candidate
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

def DirectSourceStructuralValidatedNumericalPredictionExplanationAt
    (model :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedValidatedNumericalPredictionPhenomenon ()

theorem established_prediction_iff_selected_setup_protocol_and_outputs
    {calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value} :
    context.EstablishedValidatedNumericalPredictionAt calculation ↔
      context.SelectedValidatedNumericalModelSetupAt calculation ∧
        calculation.numericalProtocolAt
            calculation.system calculation.run calculation.regime ∧
          calculation.validationChecksPassAt
              calculation.system calculation.run calculation.regime ∧
            calculation.reliableForObservableAt
                calculation.system calculation.run calculation.observable
                  calculation.regime ∧
              calculation.SelectedNumericalResult := by
  rfl

def SelectedNumericalResultAt
    (calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value) : Prop :=
  context.SelectedValidatedNumericalSemanticsAt calculation ∧
    calculation.SelectedNumericalResult

def selectedValidatedNumericalCheck
    (check : ValidatedNumericalCheck) : Prop :=
  check = .declaredValidationSuite

/-!
The technical route realizes the neutral computational-evidence paradigm at
the level of its selected finite model and reported value. The shared adapter
does not add mathematical-proof or physical-establishment semantics.
-/
def toComputationalEvidenceContext :
    ComputationalEvidenceContext
      (ValidatedNumericalCalculationModel
        System Run Regime Observable Value)
      Run Value Value ValidatedNumericalCheck Regime where
  modelScopedAt := fun calculation regime =>
    context.SelectedValidatedNumericalSemanticsAt calculation /\
      calculation.regime = regime /\
        calculation.NumericalPredictionSetup
  runRepresentsModelAt := fun run calculation regime =>
    run = calculation.run /\ calculation.regime = regime
  runExecutedAt := fun run calculation regime =>
    run = calculation.run /\
      calculation.regime = regime /\
        calculation.numericalProtocolAt
          calculation.system run regime
  resultProducedAt := fun result run calculation regime =>
    run = calculation.run /\
      calculation.regime = regime /\
        calculation.numericalCalculationAt
          calculation.system run calculation.observable result regime
  checkRelevantAt := fun check run calculation result claim regime =>
    check = .declaredValidationSuite /\
      run = calculation.run /\
        calculation.regime = regime /\
          result = claim
  checkPassedAt := fun check run calculation result claim regime =>
    check = .declaredValidationSuite /\
      run = calculation.run /\
        calculation.regime = regime /\
          result = claim /\
            calculation.validationChecksPassAt
              calculation.system run regime
  resultSupportsClaimAt := fun result claim run calculation regime =>
    result = claim /\
      run = calculation.run /\
        calculation.regime = regime /\
          calculation.numericalResultRepresentsPredictionAt
              calculation.system run calculation.observable result regime /\
            calculation.predicts
              (calculation.system, run) calculation.observable claim

theorem established_prediction_realizes_scoped_computational_evidence
    {calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (established :
      context.EstablishedValidatedNumericalPredictionAt calculation) :
    context.toComputationalEvidenceContext
      |>.ScopedComputationalEvidenceAt
        selectedValidatedNumericalCheck calculation.run calculation
          calculation.reportedValue calculation.reportedValue
            calculation.regime := by
  have selectedChecks :
      context.toComputationalEvidenceContext
        |>.SelectedChecksPassAt
          selectedValidatedNumericalCheck calculation.run calculation
            calculation.reportedValue calculation.reportedValue
              calculation.regime := by
    constructor
    · constructor
      · exact ⟨.declaredValidationSuite, rfl⟩
      · intro check selected
        subst check
        exact ⟨rfl, rfl, rfl, rfl⟩
    · intro check selected
      subst check
      exact ⟨rfl, rfl, rfl, rfl, established.2.2.1⟩
  exact
    ⟨⟨established.1.1, rfl, established.1.2⟩,
      ⟨rfl, rfl⟩,
      ⟨rfl, rfl, established.2.1⟩,
      ⟨rfl, rfl, established.2.2.2.2.1⟩,
      selectedChecks,
      ⟨rfl, rfl, rfl, established.2.2.2.2.2.1,
        established.2.2.2.2.2.2⟩⟩

theorem established_prediction_and_selected_result_realize_scoped_computational_evidence
    {calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (established :
      context.EstablishedValidatedNumericalPredictionAt calculation)
    (_selectedResult : context.SelectedNumericalResultAt calculation) :
    context.toComputationalEvidenceContext
      |>.ScopedComputationalEvidenceAt
        selectedValidatedNumericalCheck calculation.run calculation
          calculation.reportedValue calculation.reportedValue
            calculation.regime :=
  context.established_prediction_realizes_scoped_computational_evidence
    established

def ValidatedNumericalClaimHoldsAt
    (calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value)
    (claim : ValidatedNumericalClaim) : Prop :=
  match claim with
  | .selectedValidatedNumericalSemantics =>
      context.SelectedValidatedNumericalSemanticsAt calculation
  | .selectedNumericalSetup =>
      calculation.NumericalPredictionSetup
  | .numericalProtocol =>
      calculation.numericalProtocolAt
        calculation.system calculation.run calculation.regime
  | .validationCalculation =>
      calculation.ValidationCalculation
  | .validationInterpretationBridge =>
      calculation.ValidationInterpretationBridge
  | .predictionCalculation =>
      calculation.PredictionCalculation
  | .predictionInterpretationBridge =>
      calculation.PredictionInterpretationBridge
  | .validationChecksPass =>
      calculation.validationChecksPassAt
        calculation.system calculation.run calculation.regime
  | .reliableForObservable =>
      calculation.reliableForObservableAt
        calculation.system calculation.run calculation.observable
          calculation.regime
  | .numericalCalculation =>
      calculation.numericalCalculationAt
        calculation.system calculation.run calculation.observable
          calculation.reportedValue calculation.regime
  | .resultRepresentsPrediction =>
      calculation.numericalResultRepresentsPredictionAt
        calculation.system calculation.run calculation.observable
          calculation.reportedValue calculation.regime
  | .reportedValueIsPredicted =>
      calculation.predicts
        (calculation.system, calculation.run)
        calculation.observable calculation.reportedValue
  | .establishedValidatedNumericalPrediction =>
      context.EstablishedValidatedNumericalPredictionAt calculation

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ValidatedNumericalInterpretation
        Theory World System Run Regime Observable Value) :
    TheoryModelContext
      (ValidatedNumericalWorld
        World System Run Regime Observable Value)
      (ValidatedNumericalTheory
        Theory System Run Regime Observable Value)
      (ValidatedNumericalCalculationModel
        System Run Regime Observable Value)
      ValidatedNumericalClaim
      Unit where
  modelOf calculation theory :=
    calculation = theory.calculation ∧
      context.SelectedValidatedNumericalModelSetupAt calculation ∧
        interpretation.theoryUsesValidatedNumericalModel
          theory.theory calculation
  represents calculation world _scope :=
    calculation = world.calculation ∧
      context.SelectedValidatedNumericalModelSetupAt calculation ∧
        interpretation.validatedNumericalModelRepresentsWorld
          calculation world.world
  modelEntails calculation claim _scope :=
    context.SelectedValidatedNumericalSemanticsAt calculation ∧
      context.ValidatedNumericalClaimHoldsAt calculation claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesValidatedNumericalModel
        theory.theory theory.calculation ∧
      interpretation.theoryClaim
        theory.theory theory.calculation claim
  trueIn world claim _scope :=
    interpretation.validatedNumericalModelRepresentsWorld
        world.calculation world.world ∧
      interpretation.physicalClaim
        world.world world.calculation claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ValidatedNumericalInterpretation
        Theory World System Run Regime Observable Value)
    (theory : Theory)
    (world : World)
    (calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value) : Prop :=
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      calculation
      (validatedNumericalTheoryAt theory calculation)
      ()) ∧
    (context.toTheoryModelContext interpretation
    |>.ModelConclusionsAreWorldSound
      calculation
      (validatedNumericalWorldAt world calculation)
      ())

def TheoryModelGroundedValidatedNumericalPredictionAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ValidatedNumericalInterpretation
        Theory World System Run Regime Observable Value)
    (theory : Theory)
    (world : World)
    (calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value) : Prop :=
  context.EstablishedValidatedNumericalPredictionAt calculation ∧
    context.TheoryModelGroundingAt
      interpretation theory world calculation

theorem setup_calculations_and_bridges_make_route_applicable
    {calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (selected :
      context.SelectedValidatedNumericalSemanticsAt calculation)
    (setup : calculation.NumericalPredictionSetup)
    (protocol :
      calculation.numericalProtocolAt
        calculation.system calculation.run calculation.regime)
    (validation : calculation.ValidationCalculation)
    (validationBridge :
      calculation.ValidationInterpretationBridge)
    (predictionCalculation :
      calculation.PredictionCalculation)
    (predictionBridge :
      calculation.PredictionInterpretationBridge) :
    context.RouteApplicableAt calculation :=
  ⟨selected, setup, protocol, validation, validationBridge,
    predictionCalculation, predictionBridge⟩

/--
The raw route directly establishes the complete inhabited numerical
prediction without passing through an established wrapper.
-/
theorem applicable_route_establishes_nonvacuous_validated_numerical_prediction
    {calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (applicable : context.RouteApplicableAt calculation) :
    calculation.NonvacuousValidatedNumericalPredictionAt := by
  rcases applicable with
    ⟨_selected, setup, protocol, validation, validationBridge,
      predictionCalculation, predictionBridge⟩
  have checks := validation protocol
  have reliable := validationBridge protocol checks
  rcases predictionCalculation reliable with
    ⟨numericalResult, represents⟩
  exact
    ⟨setup.1, setup.2.1, setup.2.2, protocol, checks, reliable,
      numericalResult, represents,
      predictionBridge numericalResult represents⟩

/-- The raw route structurally explains the selected reported prediction. -/
theorem applicable_route_realizes_structural_validated_numerical_prediction_explanation
    {model :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (applicable : context.RouteApplicableAt model) :
    context.DirectStructuralValidatedNumericalPredictionExplanationAt
      model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model)
    model model.selectedValidatedNumericalPredictionConstraint
      model.selectedValidatedNumericalPredictionPhenomenon ()
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _regime, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_establishes_nonvacuous_validated_numerical_prediction
            candidateRoute⟩

/--
A realized paper derivation and the raw route explain the selected numerical
prediction without consuming the established endpoint or ordinary
explanation.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_validated_numerical_prediction_explanation
    {model :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation → Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.RouteApplicableAt model) :
    context.DirectSourceStructuralValidatedNumericalPredictionExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedValidatedNumericalPredictionDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedValidatedNumericalPredictionPhenomenon ()
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _regime, _source, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_establishes_nonvacuous_validated_numerical_prediction
            candidateRoute⟩

/-- Source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_validated_numerical_prediction_explanation_exposes_derivation
    {model :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralValidatedNumericalPredictionExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact satisfies.2.2.2.1

/-- Forgetting paper provenance retains the ordinary explanation. -/
theorem
    source_structural_validated_numerical_prediction_explanation_entails_ordinary_explanation
    {model :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation → Prop}
    (explanation :
      context.DirectSourceStructuralValidatedNumericalPredictionExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralValidatedNumericalPredictionExplanationAt
      model := by
  rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_validated_numerical_prediction_explanation
        satisfies.2.2.2.2

/-- Structural explanation entails the complete situated prediction route. -/
theorem
    structural_validated_numerical_prediction_explanation_entails_nonvacuous_prediction
    {model :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (explanation :
      context.DirectStructuralValidatedNumericalPredictionExplanationAt
        model) :
    model.NonvacuousValidatedNumericalPredictionAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model)
      model model.selectedValidatedNumericalPredictionPhenomenon ()
      explanation
  exact obtains.2.2.2

theorem applicable_route_establishes_validated_numerical_prediction
    {calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (applicable :
      context.RouteApplicableAt calculation) :
    context.EstablishedValidatedNumericalPredictionAt calculation := by
  have route := applicable
  rcases applicable with
    ⟨selected, setup, protocol, validation, validationBridge,
      predictionCalculation, predictionBridge⟩
  have checks := validation protocol
  have reliable := validationBridge protocol checks
  rcases predictionCalculation reliable with ⟨numericalResult, represents⟩
  exact
    ⟨⟨selected, setup⟩, protocol, checks, reliable,
      numericalResult, represents,
      predictionBridge numericalResult represents⟩

theorem established_prediction_exposes_selected_result
    {calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (established :
      context.EstablishedValidatedNumericalPredictionAt calculation) :
    context.SelectedNumericalResultAt calculation :=
  ⟨established.1.1, established.2.2.2.2⟩

/--
An established numerical prediction exposes one inhabited route using every
retained relation at the same five indices. The selected reported value is a
direct output of the established proposition rather than a separate witness.
-/
theorem established_prediction_exhibits_nonvacuous_route
    {calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (established :
      context.EstablishedValidatedNumericalPredictionAt calculation) :
    calculation.NonvacuousValidatedNumericalPredictionAt := by
  exact
    ⟨established.1.2.1, established.1.2.2.1,
      established.1.2.2.2, established.2.1,
      established.2.2.1, established.2.2.2.1,
      established.2.2.2.2.1, established.2.2.2.2.2.1,
      established.2.2.2.2.2.2⟩

theorem established_prediction_and_selected_result_exhibit_nonvacuous_route
    {calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (established :
      context.EstablishedValidatedNumericalPredictionAt calculation)
    (_selectedResult :
      context.SelectedNumericalResultAt calculation) :
    calculation.NonvacuousValidatedNumericalPredictionAt :=
  context.established_prediction_exhibits_nonvacuous_route established

theorem established_prediction_and_grounding_establish_grounded_prediction
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ValidatedNumericalInterpretation
        Theory World System Run Regime Observable Value)
    {theory : Theory}
    {world : World}
    {calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (established :
      context.EstablishedValidatedNumericalPredictionAt calculation)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world calculation) :
    context.TheoryModelGroundedValidatedNumericalPredictionAt
      interpretation theory world calculation :=
  ⟨established, grounding⟩

theorem established_prediction_result_and_grounding_establish_grounded_prediction
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ValidatedNumericalInterpretation
        Theory World System Run Regime Observable Value)
    {theory : Theory}
    {world : World}
    {calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (established :
      context.EstablishedValidatedNumericalPredictionAt calculation)
    (_selectedResult :
      context.SelectedNumericalResultAt calculation)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world calculation) :
    context.TheoryModelGroundedValidatedNumericalPredictionAt
      interpretation theory world calculation :=
  context.established_prediction_and_grounding_establish_grounded_prediction
    interpretation established grounding

theorem established_prediction_realizes_every_shared_claim
    {calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (established :
      context.EstablishedValidatedNumericalPredictionAt calculation) :
    ∀ claim,
      context.ValidatedNumericalClaimHoldsAt calculation claim := by
  intro claim
  cases claim with
  | selectedValidatedNumericalSemantics => exact established.1.1
  | selectedNumericalSetup => exact established.1.2
  | numericalProtocol => exact established.2.1
  | validationCalculation => exact fun _protocol => established.2.2.1
  | validationInterpretationBridge =>
      exact fun _protocol _checks => established.2.2.2.1
  | predictionCalculation =>
      exact fun _reliable =>
        ⟨established.2.2.2.2.1, established.2.2.2.2.2.1⟩
  | predictionInterpretationBridge =>
      exact fun _calculation _representation => established.2.2.2.2.2.2
  | validationChecksPass => exact established.2.2.1
  | reliableForObservable => exact established.2.2.2.1
  | numericalCalculation => exact established.2.2.2.2.1
  | resultRepresentsPrediction => exact established.2.2.2.2.2.1
  | reportedValueIsPredicted => exact established.2.2.2.2.2.2
  | establishedValidatedNumericalPrediction => exact established

theorem established_prediction_and_selected_result_realize_every_shared_claim
    {calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (established :
      context.EstablishedValidatedNumericalPredictionAt calculation)
    (_selectedResult :
      context.SelectedNumericalResultAt calculation) :
    ∀ claim,
      context.ValidatedNumericalClaimHoldsAt calculation claim :=
  context.established_prediction_realizes_every_shared_claim established

theorem established_prediction_reconstructs_complete_route
    {calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (established :
      context.EstablishedValidatedNumericalPredictionAt calculation) :
    context.RouteApplicableAt calculation :=
  ⟨established.1.1, established.1.2, established.2.1,
    (fun _protocol => established.2.2.1),
    (fun _protocol _checks => established.2.2.2.1),
    (fun _reliable =>
      ⟨established.2.2.2.2.1, established.2.2.2.2.2.1⟩),
    (fun _calculation _representation => established.2.2.2.2.2.2)⟩

/--
Ground a selected numerical model from its exact setup, paper-local theory
use and world representation, and explicit claim-transfer bridges. Protocol,
validation, reliability, calculation, and reported-result premises remain in
the technical route combined with this grounding later.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ValidatedNumericalInterpretation
        Theory World System Run Regime Observable Value)
    (theory : Theory)
    (world : World)
    (calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value)
    (setup :
      context.SelectedValidatedNumericalModelSetupAt calculation)
    (theoryUses :
      interpretation.theoryUsesValidatedNumericalModel theory calculation)
    (represents :
      interpretation.validatedNumericalModelRepresentsWorld
        calculation world)
    (theoryTransfer :
      ∀ claim,
        context.ValidatedNumericalClaimHoldsAt calculation claim →
          interpretation.theoryClaim theory calculation claim)
    (physicalTransfer :
      ∀ claim,
        context.ValidatedNumericalClaimHoldsAt calculation claim →
          interpretation.physicalClaim world calculation claim) :
    context.TheoryModelGroundingAt
      interpretation theory world calculation := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory calculation
        (validatedNumericalTheoryAt theory calculation) () ∧
      semantics.ModelConclusionsAreWorldSound calculation
        (validatedNumericalWorldAt world calculation) ()
  constructor
  · constructor
    · exact ⟨rfl, setup, theoryUses⟩
    · intro claim modelClaim
      exact ⟨theoryUses, theoryTransfer claim modelClaim.2⟩
  · constructor
    · exact ⟨rfl, setup, represents⟩
    · intro claim modelClaim
      exact ⟨represents, physicalTransfer claim modelClaim.2⟩

theorem theory_model_grounding_exposes_selected_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ValidatedNumericalInterpretation
        Theory World System Run Regime Observable Value)
    {theory : Theory}
    {world : World}
    {calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world calculation) :
    context.SelectedValidatedNumericalModelSetupAt calculation :=
  grounding.1.1.2.1

theorem grounded_prediction_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ValidatedNumericalInterpretation
        Theory World System Run Regime Observable Value}
    {theory : Theory}
    {world : World}
    {calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (grounded :
      context.TheoryModelGroundedValidatedNumericalPredictionAt
        interpretation theory world calculation) :
    context.RouteApplicableAt calculation :=
  context.established_prediction_reconstructs_complete_route grounded.1

theorem grounded_prediction_exposes_selected_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ValidatedNumericalInterpretation
        Theory World System Run Regime Observable Value}
    {theory : Theory}
    {world : World}
    {calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (grounded :
      context.TheoryModelGroundedValidatedNumericalPredictionAt
        interpretation theory world calculation) :
    context.SelectedNumericalResultAt calculation :=
  context.established_prediction_exposes_selected_result grounded.1

theorem grounded_prediction_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ValidatedNumericalInterpretation
        Theory World System Run Regime Observable Value}
    {theory : Theory}
    {world : World}
    {calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (grounded :
      context.TheoryModelGroundedValidatedNumericalPredictionAt
        interpretation theory world calculation) :
    context.TheoryModelGroundingAt
      interpretation theory world calculation :=
  grounded.2

theorem grounded_prediction_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ValidatedNumericalInterpretation
        Theory World System Run Regime Observable Value}
    {theory : Theory}
    {world : World}
    {calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (grounded :
      context.TheoryModelGroundedValidatedNumericalPredictionAt
        interpretation theory world calculation) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (validatedNumericalTheoryAt theory calculation) claim ()) ∧
        (context.toTheoryModelContext interpretation
        |>.trueIn
          (validatedNumericalWorldAt world calculation) claim ()) := by
  intro claim
  have modelConclusion :
      context.toTheoryModelContext interpretation
        |>.modelEntails calculation claim () := by
    exact
      ⟨grounded.1.1.1,
        context.established_prediction_realizes_every_shared_claim
          grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        calculation (validatedNumericalTheoryAt theory calculation)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        calculation (validatedNumericalWorldAt world calculation)
        claim () modelConclusion grounded.2.2⟩

theorem established_prediction_exposes_selected_validated_numerical_semantics
    {calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (established :
      context.EstablishedValidatedNumericalPredictionAt calculation) :
    context.SelectedValidatedNumericalSemanticsAt calculation :=
  established.1.1

theorem established_prediction_exposes_complete_setup
    {calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (established :
      context.EstablishedValidatedNumericalPredictionAt calculation) :
    calculation.NumericalPredictionSetup :=
  established.1.2

theorem established_prediction_exposes_validation_calculation
    {calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (established :
      context.EstablishedValidatedNumericalPredictionAt calculation) :
    calculation.ValidationCalculation :=
  fun _protocol => established.2.2.1

theorem established_prediction_exposes_validation_interpretation
    {calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (established :
      context.EstablishedValidatedNumericalPredictionAt calculation) :
    calculation.ValidationInterpretationBridge :=
  fun _protocol _checks => established.2.2.2.1

theorem established_prediction_exposes_prediction_calculation
    {calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (established :
      context.EstablishedValidatedNumericalPredictionAt calculation) :
    calculation.PredictionCalculation :=
  fun _reliable =>
    ⟨established.2.2.2.2.1, established.2.2.2.2.2.1⟩

theorem established_prediction_exposes_prediction_interpretation
    {calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (established :
      context.EstablishedValidatedNumericalPredictionAt calculation) :
    calculation.PredictionInterpretationBridge :=
  fun _calculation _representation => established.2.2.2.2.2.2

theorem established_prediction_exposes_validation
    {calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (established :
      context.EstablishedValidatedNumericalPredictionAt calculation) :
    calculation.validationChecksPassAt
        calculation.system calculation.run calculation.regime ∧
      calculation.reliableForObservableAt
        calculation.system calculation.run calculation.observable
          calculation.regime :=
  ⟨established.2.2.1, established.2.2.2.1⟩

theorem established_prediction_exposes_reported_value
    {calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (established :
      context.EstablishedValidatedNumericalPredictionAt calculation) :
    ∃ value,
      calculation.numericalCalculationAt
          calculation.system calculation.run calculation.observable
            value calculation.regime ∧
        calculation.predicts
          (calculation.system, calculation.run)
            calculation.observable value := by
  exact
    ⟨calculation.reportedValue,
      established.2.2.2.2.1, established.2.2.2.2.2.2⟩

theorem established_prediction_exposes_complete_route
    {calculation :
      ValidatedNumericalCalculationModel
        System Run Regime Observable Value}
    (established :
      context.EstablishedValidatedNumericalPredictionAt calculation) :
    context.RouteApplicableAt calculation :=
  context.established_prediction_reconstructs_complete_route established

namespace Countermodels

inductive TestRun where
  | selected
  | untested
deriving DecidableEq

def checksWithoutReliability :
    ValidatedNumericalPredictionContext
      Unit TestRun Unit Unit Unit where
  selectedSystem := ()
  selectedRun := .selected
  selectedRegime := ()
  selectedObservable := ()
  selectedReportedValue := ()
  predictions :=
    { observableIn := fun _ _ => True
      predicts := fun _ _ _ => True }
  validity := { validAt := fun _ _ => True }
  observableSelectedAt := fun _ _ _ _ => True
  numericalProtocolAt := fun _ _ _ => True
  validationChecksPassAt := fun _ _ _ => True
  reliableForObservableAt := fun _ _ _ _ => False
  numericalCalculationAt := fun _ _ _ _ _ => True
  numericalResultRepresentsPredictionAt := fun _ _ _ _ _ => True

theorem protocol_and_checks_do_not_supply_reliability :
    checksWithoutReliability.numericalProtocolAt
        () .selected () ∧
      checksWithoutReliability.validationChecksPassAt
        () .selected () ∧
      ¬checksWithoutReliability.reliableForObservableAt
        () .selected () () :=
  ⟨trivial, trivial, id⟩

def reliabilityWithoutCalculation :
    ValidatedNumericalPredictionContext
      Unit TestRun Unit Unit Unit where
  selectedSystem := ()
  selectedRun := .selected
  selectedRegime := ()
  selectedObservable := ()
  selectedReportedValue := ()
  predictions :=
    { observableIn := fun _ _ => True
      predicts := fun _ _ _ => True }
  validity := { validAt := fun _ _ => True }
  observableSelectedAt := fun _ _ _ _ => True
  numericalProtocolAt := fun _ _ _ => True
  validationChecksPassAt := fun _ _ _ => True
  reliableForObservableAt := fun _ _ _ _ => True
  numericalCalculationAt := fun _ _ _ _ _ => False
  numericalResultRepresentsPredictionAt := fun _ _ _ _ _ => True

def reliabilityWithoutCalculationModel :
    ValidatedNumericalCalculationModel
      Unit TestRun Unit Unit Unit :=
  reliabilityWithoutCalculation.selectedModel

theorem reliability_does_not_perform_prediction_calculation :
    reliabilityWithoutCalculationModel.reliableForObservableAt
        reliabilityWithoutCalculationModel.system
          reliabilityWithoutCalculationModel.run
            reliabilityWithoutCalculationModel.observable
              reliabilityWithoutCalculationModel.regime ∧
      ¬reliabilityWithoutCalculationModel.PredictionCalculation := by
  constructor
  · trivial
  · intro calculation
    rcases calculation trivial with ⟨result, _representation⟩
    exact result

def representedResultWithoutPredictionBridge :
    ValidatedNumericalPredictionContext
      Unit TestRun Unit Unit Unit where
  selectedSystem := ()
  selectedRun := .selected
  selectedRegime := ()
  selectedObservable := ()
  selectedReportedValue := ()
  predictions :=
    { observableIn := fun _ _ => True
      predicts := fun _ _ _ => False }
  validity := { validAt := fun _ _ => True }
  observableSelectedAt := fun _ _ _ _ => True
  numericalProtocolAt := fun _ _ _ => True
  validationChecksPassAt := fun _ _ _ => True
  reliableForObservableAt := fun _ _ _ _ => True
  numericalCalculationAt := fun _ _ _ _ _ => True
  numericalResultRepresentsPredictionAt := fun _ _ _ _ _ => True

def representedResultWithoutPredictionBridgeModel :
    ValidatedNumericalCalculationModel
      Unit TestRun Unit Unit Unit :=
  representedResultWithoutPredictionBridge.selectedModel

theorem calculation_and_representation_need_a_prediction_bridge :
    representedResultWithoutPredictionBridgeModel.numericalCalculationAt
        () .selected () () () ∧
      (representedResultWithoutPredictionBridgeModel
          |>.numericalResultRepresentsPredictionAt
            () .selected () () ()) ∧
      ¬(representedResultWithoutPredictionBridgeModel
          |>.PredictionInterpretationBridge) := by
  refine ⟨trivial, trivial, ?_⟩
  intro bridge
  exact bridge trivial trivial

def vacuousCalculationsWithoutSetup :
    ValidatedNumericalPredictionContext
      Unit TestRun Unit Unit Unit where
  selectedSystem := ()
  selectedRun := .selected
  selectedRegime := ()
  selectedObservable := ()
  selectedReportedValue := ()
  predictions :=
    { observableIn := fun _ _ => True
      predicts := fun _ _ _ => False }
  validity := { validAt := fun _ _ => False }
  observableSelectedAt := fun _ _ _ _ => True
  numericalProtocolAt := fun _ _ _ => False
  validationChecksPassAt := fun _ _ _ => False
  reliableForObservableAt := fun _ _ _ _ => False
  numericalCalculationAt := fun _ _ _ _ _ => False
  numericalResultRepresentsPredictionAt := fun _ _ _ _ _ => False

def vacuousCalculationsWithoutSetupModel :
    ValidatedNumericalCalculationModel
      Unit TestRun Unit Unit Unit :=
  vacuousCalculationsWithoutSetup.selectedModel

theorem implication_valued_calculations_without_setup_are_not_applicable :
    vacuousCalculationsWithoutSetupModel.ValidationCalculation ∧
      (vacuousCalculationsWithoutSetupModel
          |>.ValidationInterpretationBridge) ∧
        vacuousCalculationsWithoutSetupModel.PredictionCalculation ∧
          (vacuousCalculationsWithoutSetupModel
              |>.PredictionInterpretationBridge) ∧
            ¬(vacuousCalculationsWithoutSetupModel
                |>.NumericalPredictionSetup) ∧
              ¬vacuousCalculationsWithoutSetupModel.numericalProtocolAt
                  () .selected () ∧
                ¬vacuousCalculationsWithoutSetup.RouteApplicableAt
                    vacuousCalculationsWithoutSetupModel ∧
                  ¬(vacuousCalculationsWithoutSetup
                    |>.EstablishedValidatedNumericalPredictionAt
                      vacuousCalculationsWithoutSetupModel) := by
  have validation :
      vacuousCalculationsWithoutSetupModel.ValidationCalculation := by
    intro protocol
    exact False.elim protocol
  have validationBridge :
      vacuousCalculationsWithoutSetupModel
        |>.ValidationInterpretationBridge := by
    intro protocol
    exact False.elim protocol
  have calculation :
      vacuousCalculationsWithoutSetupModel.PredictionCalculation := by
    intro reliable
    exact False.elim reliable
  have predictionBridge :
      vacuousCalculationsWithoutSetupModel
        |>.PredictionInterpretationBridge := by
    intro numericalResult
    exact False.elim numericalResult
  have noSetup :
      ¬(vacuousCalculationsWithoutSetupModel
        |>.NumericalPredictionSetup) := by
    intro setup
    exact False.elim setup.1
  have noProtocol :
      ¬vacuousCalculationsWithoutSetup.numericalProtocolAt
        () .selected () :=
    id
  have noRoute :
      ¬vacuousCalculationsWithoutSetup.RouteApplicableAt
        vacuousCalculationsWithoutSetupModel := by
    intro route
    exact noSetup route.2.1
  exact
    ⟨validation, validationBridge, calculation, predictionBridge,
      noSetup, noProtocol, noRoute, fun established =>
        noSetup established.1.2⟩

def selectedRunOnly :
    ValidatedNumericalPredictionContext
      Unit TestRun Unit Unit Unit where
  selectedSystem := ()
  selectedRun := .selected
  selectedRegime := ()
  selectedObservable := ()
  selectedReportedValue := ()
  predictions :=
    { observableIn := fun _ _ => True
      predicts := fun description _ _ =>
        description.2 = .selected }
  validity :=
    { validAt := fun description _ =>
        description.2 = .selected }
  observableSelectedAt := fun _ _ run _ => run = .selected
  numericalProtocolAt := fun _ run _ => run = .selected
  validationChecksPassAt := fun _ run _ => run = .selected
  reliableForObservableAt := fun _ run _ _ => run = .selected
  numericalCalculationAt := fun _ run _ _ _ => run = .selected
  numericalResultRepresentsPredictionAt :=
    fun _ run _ _ _ => run = .selected

def selectedRunModel :
    ValidatedNumericalCalculationModel
      Unit TestRun Unit Unit Unit :=
  selectedRunOnly.selectedModel

def untestedRunModel :
    ValidatedNumericalCalculationModel
      Unit TestRun Unit Unit Unit :=
  selectedRunOnly.calculationModelAt () .untested () () ()

theorem one_validated_run_does_not_transfer_to_an_untested_run :
    selectedRunModel.NumericalPredictionSetup ∧
      ¬untestedRunModel.NumericalPredictionSetup := by
  constructor
  · exact ⟨rfl, trivial, rfl⟩
  · intro setup
    cases setup.1

inductive TestValue where
  | reported
  | arbitrary
deriving DecidableEq

def oneReportedValueOnly :
    ValidatedNumericalPredictionContext
      Unit TestRun Unit Unit TestValue where
  selectedSystem := ()
  selectedRun := .selected
  selectedRegime := ()
  selectedObservable := ()
  selectedReportedValue := .arbitrary
  predictions :=
    { observableIn := fun _ _ => True
      predicts := fun _ _ value => value = .reported }
  validity := { validAt := fun _ _ => True }
  observableSelectedAt := fun _ _ _ _ => True
  numericalProtocolAt := fun _ _ _ => True
  validationChecksPassAt := fun _ _ _ => True
  reliableForObservableAt := fun _ _ _ _ => True
  numericalCalculationAt := fun _ _ _ value _ => value = .reported
  numericalResultRepresentsPredictionAt :=
    fun _ _ _ value _ => value = .reported

def reportedValueModel :
    ValidatedNumericalCalculationModel
      Unit TestRun Unit Unit TestValue :=
  oneReportedValueOnly.calculationModelAt
    () .selected () () .reported

def arbitraryValueModel :
    ValidatedNumericalCalculationModel
      Unit TestRun Unit Unit TestValue :=
  oneReportedValueOnly.selectedModel

theorem existential_result_for_different_value_does_not_establish_selected_prediction :
    arbitraryValueModel.reportedValue = .arbitrary ∧
      (∃ value,
        value ≠ arbitraryValueModel.reportedValue ∧
          arbitraryValueModel.numericalCalculationAt
              arbitraryValueModel.system arbitraryValueModel.run
                arbitraryValueModel.observable value arbitraryValueModel.regime ∧
            arbitraryValueModel.numericalResultRepresentsPredictionAt
                arbitraryValueModel.system arbitraryValueModel.run
                  arbitraryValueModel.observable value arbitraryValueModel.regime ∧
              arbitraryValueModel.predicts
                (arbitraryValueModel.system, arbitraryValueModel.run)
                  arbitraryValueModel.observable value) ∧
        ¬oneReportedValueOnly.RouteApplicableAt arbitraryValueModel ∧
          ¬oneReportedValueOnly.EstablishedValidatedNumericalPredictionAt
            arbitraryValueModel := by
  refine ⟨rfl, ⟨.reported, by decide, rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro route
    have checks := route.2.2.2.1 route.2.2.1
    have reliable := route.2.2.2.2.1 route.2.2.1 checks
    have selectedCalculation := route.2.2.2.2.2.1 reliable
    exact TestValue.noConfusion selectedCalculation.1
  · intro established
    exact TestValue.noConfusion established.2.2.2.2.1

def completedNumericalContext :
    ValidatedNumericalPredictionContext
      Unit TestRun Unit Unit Unit where
  selectedSystem := ()
  selectedRun := .selected
  selectedRegime := ()
  selectedObservable := ()
  selectedReportedValue := ()
  predictions :=
    { observableIn := fun _ _ => True
      predicts := fun _ _ _ => True }
  validity := { validAt := fun _ _ => True }
  observableSelectedAt := fun _ _ _ _ => True
  numericalProtocolAt := fun _ _ _ => True
  validationChecksPassAt := fun _ _ _ => True
  reliableForObservableAt := fun _ _ _ _ => True
  numericalCalculationAt := fun _ _ _ _ _ => True
  numericalResultRepresentsPredictionAt := fun _ _ _ _ _ => True

def completedNumericalModel :
    ValidatedNumericalCalculationModel
      Unit TestRun Unit Unit Unit :=
  completedNumericalContext.selectedModel

theorem completedNumericalResult :
    completedNumericalContext.EstablishedValidatedNumericalPredictionAt
      completedNumericalModel := by
  exact
    ⟨⟨rfl, ⟨trivial, trivial, trivial⟩⟩,
      trivial, trivial, trivial, trivial, trivial, trivial⟩

theorem completedNumericalRoute :
    completedNumericalContext.RouteApplicableAt
      completedNumericalModel :=
  completedNumericalContext
    |>.established_prediction_reconstructs_complete_route
      completedNumericalResult

theorem completed_prediction_realizes_ordinary_structural_explanation :
    completedNumericalContext
      |>.DirectStructuralValidatedNumericalPredictionExplanationAt
        completedNumericalModel :=
  completedNumericalContext
    |>.applicable_route_realizes_structural_validated_numerical_prediction_explanation
      completedNumericalRoute

def absentValidatedNumericalDerivation : Unit → Prop :=
  fun _ => False

/--
A completed prediction and its ordinary explanation do not manufacture a
paper-local validation derivation.
-/
theorem
    completed_prediction_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    completedNumericalContext.EstablishedValidatedNumericalPredictionAt
        completedNumericalModel ∧
      (completedNumericalContext
        |>.DirectStructuralValidatedNumericalPredictionExplanationAt
          completedNumericalModel) ∧
        ¬(completedNumericalContext
          |>.DirectSourceStructuralValidatedNumericalPredictionExplanationAt
            completedNumericalModel () absentValidatedNumericalDerivation) := by
  refine
    ⟨completedNumericalResult,
      completed_prediction_realizes_ordinary_structural_explanation, ?_⟩
  intro sourceExplanation
  exact
    completedNumericalContext
      |>.source_structural_validated_numerical_prediction_explanation_exposes_derivation
        sourceExplanation

inductive TestTheory where
  | selected

inductive TestWorld where
  | selected

def theoryRejectsEstablishedPrediction :
    ValidatedNumericalInterpretation
      TestTheory TestWorld Unit TestRun Unit Unit Unit where
  theoryUsesValidatedNumericalModel := fun _ _ => True
  validatedNumericalModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    claim ≠ .establishedValidatedNumericalPrediction
  physicalClaim := fun _ _ _ => True

theorem completed_prediction_does_not_supply_theory_model_grounding :
    completedNumericalContext.EstablishedValidatedNumericalPredictionAt
        completedNumericalModel ∧
      ¬completedNumericalContext.TheoryModelGroundingAt
        theoryRejectsEstablishedPrediction
        .selected .selected completedNumericalModel := by
  refine ⟨completedNumericalResult, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      ValidatedNumericalClaim.establishedValidatedNumericalPrediction
      ⟨completedNumericalResult.1.1, completedNumericalResult⟩
  exact transferred.2 rfl

def allValidatedNumericalClaimsDeclaredTrue :
    ValidatedNumericalInterpretation
      TestTheory TestWorld Unit TestRun Unit Unit Unit where
  theoryUsesValidatedNumericalModel := fun _ _ => True
  validatedNumericalModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def checksWithoutReliabilityModel :
    ValidatedNumericalCalculationModel
      Unit TestRun Unit Unit Unit :=
  checksWithoutReliability.selectedModel

def declaredGroundingWithoutNumericalRoute :
    checksWithoutReliability.TheoryModelGroundingAt
      allValidatedNumericalClaimsDeclaredTrue .selected .selected
        checksWithoutReliabilityModel := by
  apply
    checksWithoutReliability
      |>.theory_model_inputs_establish_grounding
        allValidatedNumericalClaimsDeclaredTrue .selected .selected
          checksWithoutReliabilityModel
  · exact ⟨rfl, ⟨trivial, trivial, trivial⟩⟩
  · trivial
  · trivial
  · intro _claim _modelClaim
    trivial
  · intro _claim _modelClaim
    trivial

theorem theory_model_grounding_does_not_supply_validated_numerical_route :
    checksWithoutReliability.TheoryModelGroundingAt
        allValidatedNumericalClaimsDeclaredTrue .selected .selected
          checksWithoutReliabilityModel ∧
      ¬checksWithoutReliability.RouteApplicableAt
        checksWithoutReliabilityModel := by
  refine ⟨declaredGroundingWithoutNumericalRoute, ?_⟩
  intro route
  have reliable :=
    route.2.2.2.2.1 route.2.2.1
      (route.2.2.2.1 route.2.2.1)
  exact protocol_and_checks_do_not_supply_reliability.2.2 reliable

/--
The selected system/run/regime/observable setup can be grounded before the
protocol has acquired the reliability and selected prediction outputs.
-/
theorem selected_numerical_setup_can_ground_without_reliability_or_prediction :
    checksWithoutReliability.SelectedValidatedNumericalModelSetupAt
        checksWithoutReliabilityModel ∧
      checksWithoutReliability.TheoryModelGroundingAt
          allValidatedNumericalClaimsDeclaredTrue .selected .selected
            checksWithoutReliabilityModel ∧
        ¬checksWithoutReliabilityModel.reliableForObservableAt
            checksWithoutReliabilityModel.system
              checksWithoutReliabilityModel.run
                checksWithoutReliabilityModel.observable
                  checksWithoutReliabilityModel.regime ∧
          ¬checksWithoutReliability.EstablishedValidatedNumericalPredictionAt
            checksWithoutReliabilityModel := by
  refine ⟨?_, declaredGroundingWithoutNumericalRoute, id, ?_⟩
  · exact
      checksWithoutReliability
        |>.theory_model_grounding_exposes_selected_setup
          allValidatedNumericalClaimsDeclaredTrue
            declaredGroundingWithoutNumericalRoute
  · intro established
    exact established.2.2.2.1

def numericalOutputsWithoutSetup :
    ValidatedNumericalPredictionContext
      Unit TestRun Unit Unit Unit where
  selectedSystem := ()
  selectedRun := .selected
  selectedRegime := ()
  selectedObservable := ()
  selectedReportedValue := ()
  predictions :=
    { observableIn := fun _ _ => False
      predicts := fun _ _ _ => True }
  validity := { validAt := fun _ _ => False }
  observableSelectedAt := fun _ _ _ _ => False
  numericalProtocolAt := fun _ _ _ => True
  validationChecksPassAt := fun _ _ _ => True
  reliableForObservableAt := fun _ _ _ _ => True
  numericalCalculationAt := fun _ _ _ _ _ => True
  numericalResultRepresentsPredictionAt := fun _ _ _ _ _ => True

def numericalOutputsWithoutSetupModel :
    ValidatedNumericalCalculationModel
      Unit TestRun Unit Unit Unit :=
  numericalOutputsWithoutSetup.selectedModel

/-- Direct numerical outputs cannot replace a valid selected model setup. -/
theorem numerical_outputs_without_selected_setup_cannot_ground :
    numericalOutputsWithoutSetupModel.numericalProtocolAt
        numericalOutputsWithoutSetupModel.system
          numericalOutputsWithoutSetupModel.run
            numericalOutputsWithoutSetupModel.regime ∧
      numericalOutputsWithoutSetupModel.validationChecksPassAt
          numericalOutputsWithoutSetupModel.system
            numericalOutputsWithoutSetupModel.run
              numericalOutputsWithoutSetupModel.regime ∧
        numericalOutputsWithoutSetupModel.reliableForObservableAt
            numericalOutputsWithoutSetupModel.system
              numericalOutputsWithoutSetupModel.run
                numericalOutputsWithoutSetupModel.observable
                  numericalOutputsWithoutSetupModel.regime ∧
          numericalOutputsWithoutSetupModel.SelectedNumericalResult ∧
            ¬numericalOutputsWithoutSetup.TheoryModelGroundingAt
              allValidatedNumericalClaimsDeclaredTrue .selected .selected
                numericalOutputsWithoutSetupModel := by
  refine ⟨trivial, trivial, trivial, ⟨trivial, trivial, trivial⟩, ?_⟩
  intro grounding
  have selectedSetup :=
    numericalOutputsWithoutSetup
      |>.theory_model_grounding_exposes_selected_setup
        allValidatedNumericalClaimsDeclaredTrue grounding
  exact selectedSetup.2.1

theorem theory_and_world_prediction_claims_do_not_reconstruct_numerical_route :
  let calculation :=
      vacuousCalculationsWithoutSetupModel
    let semantic :=
      vacuousCalculationsWithoutSetup.toTheoryModelContext
        allValidatedNumericalClaimsDeclaredTrue
    semantic.theoryEntails
        (validatedNumericalTheoryAt TestTheory.selected calculation)
        .establishedValidatedNumericalPrediction () ∧
      semantic.trueIn
          (validatedNumericalWorldAt TestWorld.selected calculation)
          .establishedValidatedNumericalPrediction () ∧
        ¬(vacuousCalculationsWithoutSetup
          |>.EstablishedValidatedNumericalPredictionAt
            calculation) := by
  dsimp
  refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ?_⟩
  intro established
  exact
    implication_valued_calculations_without_setup_are_not_applicable.2.2.2.2.2.2.2
      established

def selectedSemanticsContext :
    ValidatedNumericalPredictionContext
      Bool Bool Bool Bool Bool where
  selectedSystem := false
  selectedRun := false
  selectedRegime := false
  selectedObservable := false
  selectedReportedValue := false
  predictions :=
    { observableIn := fun observable regime =>
        observable = false ∧ regime = false
      predicts := fun systemRun observable value =>
        systemRun = (false, false) ∧ observable = false ∧ value = false }
  validity :=
    { validAt := fun systemRun regime =>
        systemRun = (false, false) ∧ regime = false }
  observableSelectedAt := fun observable system run regime =>
    observable = false ∧ system = false ∧ run = false ∧ regime = false
  numericalProtocolAt := fun system run regime =>
    system = false ∧ run = false ∧ regime = false
  validationChecksPassAt := fun system run regime =>
    system = false ∧ run = false ∧ regime = false
  reliableForObservableAt := fun system run observable regime =>
    system = false ∧ run = false ∧ observable = false ∧ regime = false
  numericalCalculationAt := fun system run observable value regime =>
    system = false ∧ run = false ∧ observable = false ∧
      value = false ∧ regime = false
  numericalResultRepresentsPredictionAt :=
    fun system run observable value regime =>
      system = false ∧ run = false ∧ observable = false ∧
        value = false ∧ regime = false

def selectedSemanticsCalculation :
    ValidatedNumericalCalculationModel
      Bool Bool Bool Bool Bool :=
  selectedSemanticsContext.selectedModel

def changedSystemCalculation :
    ValidatedNumericalCalculationModel
      Bool Bool Bool Bool Bool :=
  { selectedSemanticsCalculation with system := true }

def changedRunCalculation :
    ValidatedNumericalCalculationModel
      Bool Bool Bool Bool Bool :=
  { selectedSemanticsCalculation with run := true }

def changedRegimeCalculation :
    ValidatedNumericalCalculationModel
      Bool Bool Bool Bool Bool :=
  { selectedSemanticsCalculation with regime := true }

def changedObservableCalculation :
    ValidatedNumericalCalculationModel
      Bool Bool Bool Bool Bool :=
  { selectedSemanticsCalculation with observable := true }

def changedReportedValueCalculation :
    ValidatedNumericalCalculationModel
      Bool Bool Bool Bool Bool :=
  { selectedSemanticsCalculation with reportedValue := true }

def changedValidityCalculation :
    ValidatedNumericalCalculationModel
      Bool Bool Bool Bool Bool :=
  { selectedSemanticsCalculation with validAt := fun _ _ => False }

def changedObservableScopeCalculation :
    ValidatedNumericalCalculationModel
      Bool Bool Bool Bool Bool :=
  { selectedSemanticsCalculation with observableIn := fun _ _ => False }

def changedPredictionCalculation :
    ValidatedNumericalCalculationModel
      Bool Bool Bool Bool Bool :=
  { selectedSemanticsCalculation with predicts := fun _ _ _ => False }

def changedObservableSelectionCalculation :
    ValidatedNumericalCalculationModel
      Bool Bool Bool Bool Bool :=
  { selectedSemanticsCalculation with
      observableSelectedAt := fun _ _ _ _ => False }

def changedProtocolCalculation :
    ValidatedNumericalCalculationModel
      Bool Bool Bool Bool Bool :=
  { selectedSemanticsCalculation with
      numericalProtocolAt := fun _ _ _ => False }

def changedValidationCalculation :
    ValidatedNumericalCalculationModel
      Bool Bool Bool Bool Bool :=
  { selectedSemanticsCalculation with
      validationChecksPassAt := fun _ _ _ => False }

def changedReliabilityCalculation :
    ValidatedNumericalCalculationModel
      Bool Bool Bool Bool Bool :=
  { selectedSemanticsCalculation with
      reliableForObservableAt := fun _ _ _ _ => False }

def changedNumericalCalculation :
    ValidatedNumericalCalculationModel
      Bool Bool Bool Bool Bool :=
  { selectedSemanticsCalculation with
      numericalCalculationAt := fun _ _ _ _ _ => False }

def changedRepresentationCalculation :
    ValidatedNumericalCalculationModel
      Bool Bool Bool Bool Bool :=
  { selectedSemanticsCalculation with
      numericalResultRepresentsPredictionAt :=
        fun _ _ _ _ _ => False }

theorem selected_semantics_calculation_realizes_nonvacuous_validated_route :
    selectedSemanticsContext.SelectedValidatedNumericalSemanticsAt
        selectedSemanticsCalculation ∧
      selectedSemanticsCalculation.NonvacuousValidatedNumericalPredictionAt := by
  constructor
  · rfl
  · simp [ValidatedNumericalCalculationModel.NonvacuousValidatedNumericalPredictionAt,
      selectedSemanticsCalculation, selectedSemanticsContext, selectedModel,
      calculationModelAt]

inductive SelectedValidatedNumericalIndex where
  | system
  | run
  | regime
  | observable
  | reportedValue
deriving DecidableEq, Repr

def mutateSelectedValidatedNumericalIndex :
    SelectedValidatedNumericalIndex →
      ValidatedNumericalCalculationModel Bool Bool Bool Bool Bool
  | .system => changedSystemCalculation
  | .run => changedRunCalculation
  | .regime => changedRegimeCalculation
  | .observable => changedObservableCalculation
  | .reportedValue => changedReportedValueCalculation

inductive ValidatedNumericalRelationComponent where
  | validity
  | observableScope
  | prediction
  | observableSelection
  | protocol
  | validation
  | reliability
  | numericalCalculation
  | predictionRepresentation
deriving DecidableEq, Repr

def mutateValidatedNumericalRelation :
    ValidatedNumericalRelationComponent →
      ValidatedNumericalCalculationModel Bool Bool Bool Bool Bool
  | .validity => changedValidityCalculation
  | .observableScope => changedObservableScopeCalculation
  | .prediction => changedPredictionCalculation
  | .observableSelection => changedObservableSelectionCalculation
  | .protocol => changedProtocolCalculation
  | .validation => changedValidationCalculation
  | .reliability => changedReliabilityCalculation
  | .numericalCalculation => changedNumericalCalculation
  | .predictionRepresentation => changedRepresentationCalculation

theorem all_five_selected_numerical_indices_change_route_used_semantics
    (index : SelectedValidatedNumericalIndex) :
    selectedSemanticsCalculation.NonvacuousValidatedNumericalPredictionAt ∧
      ¬((mutateSelectedValidatedNumericalIndex index)
        |>.NonvacuousValidatedNumericalPredictionAt) := by
  refine
    ⟨selected_semantics_calculation_realizes_nonvacuous_validated_route.2, ?_⟩
  cases index <;>
    simp [mutateSelectedValidatedNumericalIndex, changedSystemCalculation,
      changedRunCalculation, changedRegimeCalculation,
      changedObservableCalculation, changedReportedValueCalculation,
      ValidatedNumericalCalculationModel.NonvacuousValidatedNumericalPredictionAt,
      selectedSemanticsCalculation, selectedSemanticsContext, selectedModel,
      calculationModelAt]

theorem all_nine_validated_numerical_relation_families_change_route_used_semantics
    (component : ValidatedNumericalRelationComponent) :
    selectedSemanticsCalculation.NonvacuousValidatedNumericalPredictionAt ∧
      ¬((mutateValidatedNumericalRelation component)
        |>.NonvacuousValidatedNumericalPredictionAt) := by
  refine
    ⟨selected_semantics_calculation_realizes_nonvacuous_validated_route.2, ?_⟩
  cases component <;>
    simp [mutateValidatedNumericalRelation, changedValidityCalculation,
      changedObservableScopeCalculation, changedPredictionCalculation,
      changedObservableSelectionCalculation, changedProtocolCalculation,
      changedValidationCalculation, changedReliabilityCalculation,
      changedNumericalCalculation, changedRepresentationCalculation,
      ValidatedNumericalCalculationModel.NonvacuousValidatedNumericalPredictionAt,
      selectedSemanticsCalculation, selectedSemanticsContext, selectedModel,
      calculationModelAt]

theorem selected_numerical_indices_and_relations_are_not_semantically_inert :
    selectedSemanticsContext.SelectedValidatedNumericalSemanticsAt
        selectedSemanticsCalculation ∧
      ¬selectedSemanticsContext.SelectedValidatedNumericalSemanticsAt
        changedSystemCalculation ∧
      ¬selectedSemanticsContext.SelectedValidatedNumericalSemanticsAt
        changedRunCalculation ∧
      ¬selectedSemanticsContext.SelectedValidatedNumericalSemanticsAt
        changedRegimeCalculation ∧
      ¬selectedSemanticsContext.SelectedValidatedNumericalSemanticsAt
        changedObservableCalculation ∧
      ¬selectedSemanticsContext.SelectedValidatedNumericalSemanticsAt
        changedReportedValueCalculation ∧
      ¬selectedSemanticsContext.SelectedValidatedNumericalSemanticsAt
        changedValidityCalculation ∧
      ¬selectedSemanticsContext.SelectedValidatedNumericalSemanticsAt
        changedObservableScopeCalculation ∧
      ¬selectedSemanticsContext.SelectedValidatedNumericalSemanticsAt
        changedPredictionCalculation ∧
      ¬selectedSemanticsContext.SelectedValidatedNumericalSemanticsAt
        changedObservableSelectionCalculation ∧
      ¬selectedSemanticsContext.SelectedValidatedNumericalSemanticsAt
        changedProtocolCalculation ∧
      ¬selectedSemanticsContext.SelectedValidatedNumericalSemanticsAt
        changedValidationCalculation ∧
      ¬selectedSemanticsContext.SelectedValidatedNumericalSemanticsAt
        changedReliabilityCalculation ∧
      ¬selectedSemanticsContext.SelectedValidatedNumericalSemanticsAt
        changedNumericalCalculation ∧
      ¬selectedSemanticsContext.SelectedValidatedNumericalSemanticsAt
        changedRepresentationCalculation := by
  refine
    ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro equal
    have changed := congrArg (fun model => model.system) equal
    simp [changedSystemCalculation, selectedSemanticsCalculation,
      selectedSemanticsContext, selectedModel, calculationModelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.run) equal
    simp [changedRunCalculation, selectedSemanticsCalculation,
      selectedSemanticsContext, selectedModel, calculationModelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.regime) equal
    simp [changedRegimeCalculation, selectedSemanticsCalculation,
      selectedSemanticsContext, selectedModel, calculationModelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.observable) equal
    simp [changedObservableCalculation, selectedSemanticsCalculation,
      selectedSemanticsContext, selectedModel, calculationModelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.reportedValue) equal
    simp [changedReportedValueCalculation, selectedSemanticsCalculation,
      selectedSemanticsContext, selectedModel, calculationModelAt] at changed
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrArg (fun model => model.validAt) selected)
          (false, false))
        false
    simp [changedValidityCalculation, selectedSemanticsCalculation,
      selectedSemanticsContext, selectedModel, calculationModelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrArg (fun model => model.observableIn) selected)
          false)
        false
    simp [changedObservableScopeCalculation,
      selectedSemanticsCalculation, selectedSemanticsContext,
      selectedModel, calculationModelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrArg (fun model => model.predicts) selected)
            (false, false))
          false)
        false
    simp [changedPredictionCalculation, selectedSemanticsCalculation,
      selectedSemanticsContext, selectedModel, calculationModelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrFun
              (congrArg
                (fun model => model.observableSelectedAt) selected)
              false)
            false)
          false)
        false
    simp [changedObservableSelectionCalculation,
      selectedSemanticsCalculation, selectedSemanticsContext,
      selectedModel, calculationModelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrArg (fun model => model.numericalProtocolAt) selected)
            false)
          false)
        false
    simp [changedProtocolCalculation, selectedSemanticsCalculation,
      selectedSemanticsContext, selectedModel, calculationModelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrArg
              (fun model => model.validationChecksPassAt) selected)
            false)
          false)
        false
    simp [changedValidationCalculation, selectedSemanticsCalculation,
      selectedSemanticsContext, selectedModel, calculationModelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrFun
              (congrArg
                (fun model => model.reliableForObservableAt) selected)
              false)
            false)
          false)
        false
    simp [changedReliabilityCalculation, selectedSemanticsCalculation,
      selectedSemanticsContext, selectedModel, calculationModelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrFun
              (congrFun
                (congrArg
                  (fun model => model.numericalCalculationAt) selected)
                false)
              false)
            false)
          false)
        false
    simp [changedNumericalCalculation, selectedSemanticsCalculation,
      selectedSemanticsContext, selectedModel, calculationModelAt] at atFalse
  · intro selected
    have atFalse :=
      congrFun
        (congrFun
          (congrFun
            (congrFun
              (congrFun
                (congrArg
                  (fun model =>
                    model.numericalResultRepresentsPredictionAt)
                  selected)
                false)
              false)
            false)
          false)
        false
    simp [changedRepresentationCalculation,
      selectedSemanticsCalculation, selectedSemanticsContext,
      selectedModel, calculationModelAt] at atFalse

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalNumericalPredictionSource where
  | fermiPastaUlam1955
  | zabuskyKruskal1965
  | creutz1980
deriving DecidableEq, Repr

inductive PhysicalNumericalPredictionApplication where
  | fpuQuadraticModalReturn
  | fpuCubicModeExchange
  | fpuBrokenLinearModeExchange
  | zkPeriodicSolitonTrain
  | zkPhaseFocusedNearRecurrence
  | creutzHeatBathPlaquette
  | creutzFiniteWilsonLoopFit
deriving DecidableEq, Repr

inductive PhysicalNumericalPredictionMethod where
  | finiteDifferenceParticleCoordinates
  | rectangularMeshPeriodicKdV
  | fullGroupSU2SingleLinkHeatBath
deriving DecidableEq, Repr

inductive PhysicalNumericalPredictionObservable where
  | firstModeEnergy
  | selectedModeEnergyExchange
  | solitonWidthsAndVelocities
  | periodicWaveProfile
  | averagePlaquette
  | selectedSquareWilsonLoop
deriving DecidableEq, Repr

inductive PhysicalNumericalPredictionInterpretiveClaim where
  | selectedValidatedNumericalPredictionIsEstablished
  | onePercentModeReturnIsExactFullStateRecurrence
  | selectedNonequipartitionExcludesLaterThermalization
  | totalEnergyMonitoringAloneValidatesEveryObservable
  | discreteParticleChainAutomaticallyEqualsContinuumKdV
  | exactDiscreteMomentumMakesNumericalEnergyExact
  | computedSolitonCollisionsProveExactMultisolitonIntegrability
  | finiteProfileRecurrenceExcludesAsymptoticThermalization
  | heatBathDetailedBalanceGuaranteesFiniteRunEquilibration
  | aSingleOrderedOrRandomStartSufficesForEquilibrium
  | finiteMonteCarloSampleEqualsExactPathIntegral
  | finiteWilsonLoopAreaFitProvesContinuumConfinement
  | finiteCutoffStringTensionProvesContinuumMassGap
  | finiteLatticeAgreementAutomaticallyTakesTheContinuumLimit
deriving DecidableEq, Repr

structure PhysicalNumericalPredictionReadout where
  source : PhysicalNumericalPredictionSource
  application : PhysicalNumericalPredictionApplication
  method : PhysicalNumericalPredictionMethod
  observable : PhysicalNumericalPredictionObservable
  validationCheckCount : Nat
  finiteRunSelected : Bool
  protocolChecksPassed : Bool
  observableSpecificReliabilityEstablished : Bool
  selectedObservableCalculated : Bool
  predictionInterpretationEstablished : Bool
  particleCount : Nat
  linearPeriodSubdivisionCount : Nat
  reportedCycleCount : Nat
  firstModeInitialEnergy : ℚ
  firstModeReturnEnergy : ℚ
  firstModeRelativeTolerance : ℚ
  totalEnergyRelativeDrift : ℚ
  totalEnergyRelativeTolerance : ℚ
  linearControlRelativeError : ℚ
  linearControlRelativeTolerance : ℚ
  nonlinearToLinearForceRatio : ℚ
  reportedFullStateResidual : ℚ
  reportedEquipartitionDeficit : ℚ
  laterEquipartitionDeficit : ℚ
  fixedEndpoints : Bool
  startsFromRest : Bool
  startsFromFirstMode : Bool
  particleCoordinatesIntegrated : Bool
  modalCoordinatesReadOut : Bool
  quadraticForceSelected : Bool
  cubicForceSelected : Bool
  brokenLinearForceSelected : Bool
  exactFullStateRecurrenceEstablished : Bool
  asymptoticThermalizationExcluded : Bool
  discreteChainIdentifiedWithContinuumKdV : Bool
  spatialPeriod : ℚ
  spatialMeshSpacing : ℚ
  timeStep : ℚ
  dispersionParameter : ℚ
  pulseCount : Nat
  comparedPulseCount : Nat
  solitonWidthResidual : ℚ
  solitonWidthTolerance : ℚ
  solitonVelocityResidual : ℚ
  solitonVelocityTolerance : ℚ
  discreteMomentumDrift : ℚ
  numericalEnergyDrift : ℚ
  numericalEnergyTolerance : ℚ
  firstProfileResidual : ℚ
  secondProfileResidual : ℚ
  profileReturnTolerance : ℚ
  recurrenceTimeInBreakdownPeriods : ℚ
  collisionPhaseShift : ℚ
  periodicBoundaryConditions : Bool
  cosineInitialProfile : Bool
  nonlinearKdVTermRetained : Bool
  dispersiveKdVTermRetained : Bool
  rectangularMeshUsed : Bool
  numericalStabilityChecked : Bool
  isolatedSechSquaredProfileCalculated : Bool
  pulseWidthsAndVelocitiesCompared : Bool
  nonlinearCollisionObserved : Bool
  pulseIdentityRecoveredAfterCollision : Bool
  exactMultisolitonSolutionEstablished : Bool
  gaugeColorCount : Nat
  spacetimeDimension : Nat
  latticeExtent : Nat
  latticeSiteCount : Nat
  comparisonLatticeExtent : Nat
  selectedLoopSide : Nat
  maximumControlledLoopSide : Nat
  selectedLoopArea : Nat
  inverseTemperature : ℚ
  latticeSpacing : ℚ
  completedHeatBathSweepCount : Nat
  groupSupportFraction : ℚ
  conditionalBoltzmannResidual : ℚ
  detailedBalanceResidual : ℚ
  orderedStartPlaquette : ℚ
  randomStartPlaquette : ℚ
  startAgreementTolerance : ℚ
  selectedSampleMean : ℚ
  exactPathIntegralValue : ℚ
  samplingStandardError : ℚ
  finiteSizeLoopDiscrepancy : ℚ
  finiteSizeTolerance : ℚ
  loopFitResidual : ℚ
  loopFitTolerance : ℚ
  fittedStringTension : ℚ
  continuumConfinementResidual : ℚ
  continuumMassGapResidual : ℚ
  pureSU2GaugeTheorySelected : Bool
  fourDimensionalHypercubicLatticeSelected : Bool
  fullGroupHeatBathUsed : Bool
  singleLinkConditionalBoltzmannUpdate : Bool
  orderedStartCompared : Bool
  randomStartCompared : Bool
  finiteRunEquilibrationChecked : Bool
  plaquetteGaugeInvariant : Bool
  wilsonLoopGaugeInvariant : Bool
  finiteSizeComparisonPerformed : Bool
  selectedLoopFitPerformed : Bool
  infiniteVolumeLimitTaken : Bool
  continuumExtrapolationPerformed : Bool

def physicalFermiPastaUlam1955QuadraticModalReturnReadout :
    PhysicalNumericalPredictionReadout where
  source := .fermiPastaUlam1955
  application := .fpuQuadraticModalReturn
  method := .finiteDifferenceParticleCoordinates
  observable := .firstModeEnergy
  validationCheckCount := 2
  finiteRunSelected := true
  protocolChecksPassed := true
  observableSpecificReliabilityEstablished := true
  selectedObservableCalculated := true
  predictionInterpretationEstablished := true
  particleCount := 32
  linearPeriodSubdivisionCount := 500
  reportedCycleCount := 30000
  firstModeInitialEnergy := 100
  firstModeReturnEnergy := 99
  firstModeRelativeTolerance := 1 / 100
  totalEnergyRelativeDrift := 1 / 1000
  totalEnergyRelativeTolerance := 1 / 100
  linearControlRelativeError := 1 / 100
  linearControlRelativeTolerance := 1 / 100
  nonlinearToLinearForceRatio := 1 / 10
  reportedFullStateResidual := 1
  reportedEquipartitionDeficit := 1
  laterEquipartitionDeficit := 0
  fixedEndpoints := true
  startsFromRest := true
  startsFromFirstMode := true
  particleCoordinatesIntegrated := true
  modalCoordinatesReadOut := true
  quadraticForceSelected := true
  cubicForceSelected := false
  brokenLinearForceSelected := false
  exactFullStateRecurrenceEstablished := false
  asymptoticThermalizationExcluded := false
  discreteChainIdentifiedWithContinuumKdV := false
  spatialPeriod := 0
  spatialMeshSpacing := 0
  timeStep := 0
  dispersionParameter := 0
  pulseCount := 0
  comparedPulseCount := 0
  solitonWidthResidual := 0
  solitonWidthTolerance := 0
  solitonVelocityResidual := 0
  solitonVelocityTolerance := 0
  discreteMomentumDrift := 0
  numericalEnergyDrift := 0
  numericalEnergyTolerance := 0
  firstProfileResidual := 0
  secondProfileResidual := 0
  profileReturnTolerance := 0
  recurrenceTimeInBreakdownPeriods := 0
  collisionPhaseShift := 0
  periodicBoundaryConditions := false
  cosineInitialProfile := false
  nonlinearKdVTermRetained := false
  dispersiveKdVTermRetained := false
  rectangularMeshUsed := false
  numericalStabilityChecked := false
  isolatedSechSquaredProfileCalculated := false
  pulseWidthsAndVelocitiesCompared := false
  nonlinearCollisionObserved := false
  pulseIdentityRecoveredAfterCollision := false
  exactMultisolitonSolutionEstablished := false
  gaugeColorCount := 0
  spacetimeDimension := 0
  latticeExtent := 0
  latticeSiteCount := 0
  comparisonLatticeExtent := 0
  selectedLoopSide := 0
  maximumControlledLoopSide := 0
  selectedLoopArea := 0
  inverseTemperature := 0
  latticeSpacing := 0
  completedHeatBathSweepCount := 0
  groupSupportFraction := 0
  conditionalBoltzmannResidual := 0
  detailedBalanceResidual := 0
  orderedStartPlaquette := 0
  randomStartPlaquette := 0
  startAgreementTolerance := 0
  selectedSampleMean := 0
  exactPathIntegralValue := 0
  samplingStandardError := 0
  finiteSizeLoopDiscrepancy := 0
  finiteSizeTolerance := 0
  loopFitResidual := 0
  loopFitTolerance := 0
  fittedStringTension := 0
  continuumConfinementResidual := 0
  continuumMassGapResidual := 0
  pureSU2GaugeTheorySelected := false
  fourDimensionalHypercubicLatticeSelected := false
  fullGroupHeatBathUsed := false
  singleLinkConditionalBoltzmannUpdate := false
  orderedStartCompared := false
  randomStartCompared := false
  finiteRunEquilibrationChecked := false
  plaquetteGaugeInvariant := false
  wilsonLoopGaugeInvariant := false
  finiteSizeComparisonPerformed := false
  selectedLoopFitPerformed := false
  infiniteVolumeLimitTaken := false
  continuumExtrapolationPerformed := false

def physicalFermiPastaUlam1955CubicModeExchangeReadout :
    PhysicalNumericalPredictionReadout :=
  { physicalFermiPastaUlam1955QuadraticModalReturnReadout with
    application := .fpuCubicModeExchange
    observable := .selectedModeEnergyExchange
    firstModeReturnEnergy := 97
    quadraticForceSelected := false
    cubicForceSelected := true }

def physicalFermiPastaUlam1955BrokenLinearModeExchangeReadout :
    PhysicalNumericalPredictionReadout :=
  { physicalFermiPastaUlam1955QuadraticModalReturnReadout with
    application := .fpuBrokenLinearModeExchange
    observable := .selectedModeEnergyExchange
    particleCount := 16
    firstModeReturnEnergy := 96
    startsFromFirstMode := false
    quadraticForceSelected := false
    brokenLinearForceSelected := true }

def physicalZabuskyKruskal1965PeriodicSolitonReadout :
    PhysicalNumericalPredictionReadout :=
  { physicalFermiPastaUlam1955QuadraticModalReturnReadout with
    source := .zabuskyKruskal1965
    application := .zkPeriodicSolitonTrain
    method := .rectangularMeshPeriodicKdV
    observable := .solitonWidthsAndVelocities
    spatialPeriod := 2
    spatialMeshSpacing := 1 / 32
    timeStep := 1 / 1000
    dispersionParameter := 22 / 1000
    pulseCount := 8
    comparedPulseCount := 7
    solitonWidthResidual := 1 / 1000
    solitonWidthTolerance := 1 / 100
    solitonVelocityResidual := 1 / 10
    solitonVelocityTolerance := 1 / 5
    discreteMomentumDrift := 0
    numericalEnergyDrift := 1 / 100000
    numericalEnergyTolerance := 1 / 100000
    firstProfileResidual := 1 / 100
    secondProfileResidual := 2 / 100
    profileReturnTolerance := 1 / 100
    recurrenceTimeInBreakdownPeriods := 304 / 10
    collisionPhaseShift := 1 / 10
    periodicBoundaryConditions := true
    cosineInitialProfile := true
    nonlinearKdVTermRetained := true
    dispersiveKdVTermRetained := true
    rectangularMeshUsed := true
    numericalStabilityChecked := true
    isolatedSechSquaredProfileCalculated := true
    pulseWidthsAndVelocitiesCompared := true
    nonlinearCollisionObserved := true
    pulseIdentityRecoveredAfterCollision := true }

def physicalZabuskyKruskal1965PhaseFocusedRecurrenceReadout :
    PhysicalNumericalPredictionReadout :=
  { physicalZabuskyKruskal1965PeriodicSolitonReadout with
    application := .zkPhaseFocusedNearRecurrence
    observable := .periodicWaveProfile }

def physicalCreutz1980HeatBathPlaquetteReadout :
    PhysicalNumericalPredictionReadout :=
  { physicalFermiPastaUlam1955QuadraticModalReturnReadout with
    source := .creutz1980
    application := .creutzHeatBathPlaquette
    method := .fullGroupSU2SingleLinkHeatBath
    observable := .averagePlaquette
    gaugeColorCount := 2
    spacetimeDimension := 4
    latticeExtent := 10
    latticeSiteCount := 10000
    comparisonLatticeExtent := 8
    selectedLoopSide := 5
    maximumControlledLoopSide := 5
    selectedLoopArea := 25
    inverseTemperature := 3
    latticeSpacing := 1 / 10
    completedHeatBathSweepCount := 30
    groupSupportFraction := 1
    conditionalBoltzmannResidual := 0
    detailedBalanceResidual := 0
    orderedStartPlaquette := 49 / 100
    randomStartPlaquette := 51 / 100
    startAgreementTolerance := 1 / 20
    selectedSampleMean := 1 / 4
    exactPathIntegralValue := 13 / 50
    samplingStandardError := 1 / 20
    finiteSizeLoopDiscrepancy := 1 / 100
    finiteSizeTolerance := 1 / 20
    loopFitResidual := 1 / 100
    loopFitTolerance := 1 / 50
    fittedStringTension := 1 / 2
    continuumConfinementResidual := 1
    continuumMassGapResidual := 1
    pureSU2GaugeTheorySelected := true
    fourDimensionalHypercubicLatticeSelected := true
    periodicBoundaryConditions := true
    fullGroupHeatBathUsed := true
    singleLinkConditionalBoltzmannUpdate := true
    orderedStartCompared := true
    randomStartCompared := true
    finiteRunEquilibrationChecked := true
    plaquetteGaugeInvariant := true
    wilsonLoopGaugeInvariant := true
    finiteSizeComparisonPerformed := true
    selectedLoopFitPerformed := false }

def physicalCreutz1980FiniteWilsonLoopFitReadout :
    PhysicalNumericalPredictionReadout :=
  { physicalCreutz1980HeatBathPlaquetteReadout with
    application := .creutzFiniteWilsonLoopFit
    observable := .selectedSquareWilsonLoop
    selectedLoopFitPerformed := true }

def PhysicalValidatedNumericalEvidenceAt
    (readout : PhysicalNumericalPredictionReadout) : Prop :=
  selectedSemanticsCalculation.NonvacuousValidatedNumericalPredictionAt ∧
    0 < readout.validationCheckCount ∧
      readout.finiteRunSelected = true ∧
        readout.protocolChecksPassed = true ∧
          readout.observableSpecificReliabilityEstablished = true ∧
            readout.selectedObservableCalculated = true ∧
              readout.predictionInterpretationEstablished = true

def PhysicalFPUFiniteChainRunAt
    (readout : PhysicalNumericalPredictionReadout) : Prop :=
  PhysicalValidatedNumericalEvidenceAt readout ∧
    readout.source = .fermiPastaUlam1955 ∧
      readout.method = .finiteDifferenceParticleCoordinates ∧
        0 < readout.particleCount ∧
          readout.particleCount ≤ 64 ∧
            0 < readout.linearPeriodSubdivisionCount ∧
              readout.linearPeriodSubdivisionCount ≤ 500 ∧
                10000 ≤ readout.reportedCycleCount ∧
                  readout.nonlinearToLinearForceRatio = 1 / 10 ∧
                    0 < readout.totalEnergyRelativeTolerance ∧
                      |readout.totalEnergyRelativeDrift| ≤
                          readout.totalEnergyRelativeTolerance ∧
                        0 < readout.linearControlRelativeTolerance ∧
                          |readout.linearControlRelativeError| ≤
                              readout.linearControlRelativeTolerance ∧
                            readout.fixedEndpoints = true ∧
                              readout.startsFromRest = true ∧
                                readout.particleCoordinatesIntegrated = true ∧
                                  readout.modalCoordinatesReadOut = true ∧
                                    ((readout.application =
                                          .fpuQuadraticModalReturn ∧
                                        readout.quadraticForceSelected = true ∧
                                          readout.cubicForceSelected = false ∧
                                            readout.brokenLinearForceSelected =
                                              false) ∨
                                      (readout.application =
                                          .fpuCubicModeExchange ∧
                                        readout.quadraticForceSelected = false ∧
                                          readout.cubicForceSelected = true ∧
                                            readout.brokenLinearForceSelected =
                                              false) ∨
                                      (readout.application =
                                          .fpuBrokenLinearModeExchange ∧
                                        readout.quadraticForceSelected = false ∧
                                          readout.cubicForceSelected = false ∧
                                            readout.brokenLinearForceSelected =
                                              true)) ∧
                                      0 < readout.reportedEquipartitionDeficit ∧
                                        readout.exactFullStateRecurrenceEstablished =
                                            false ∧
                                          readout.asymptoticThermalizationExcluded =
                                              false ∧
                                            readout.discreteChainIdentifiedWithContinuumKdV =
                                              false

def PhysicalFPUQuadraticModalReturnAt
    (readout : PhysicalNumericalPredictionReadout) : Prop :=
  PhysicalFPUFiniteChainRunAt readout ∧
    readout.application = .fpuQuadraticModalReturn ∧
      readout.observable = .firstModeEnergy ∧
        readout.startsFromFirstMode = true ∧
          0 < readout.firstModeInitialEnergy ∧
            readout.firstModeRelativeTolerance = 1 / 100 ∧
              |readout.firstModeReturnEnergy -
                  readout.firstModeInitialEnergy| ≤
                readout.firstModeRelativeTolerance *
                  readout.firstModeInitialEnergy

def PhysicalFPUNonquadraticModeExchangeAt
    (readout : PhysicalNumericalPredictionReadout) : Prop :=
  PhysicalFPUFiniteChainRunAt readout ∧
    (readout.application = .fpuCubicModeExchange ∨
      readout.application = .fpuBrokenLinearModeExchange) ∧
        readout.observable = .selectedModeEnergyExchange

def PhysicalZabuskyKruskalPeriodicKdVAt
    (readout : PhysicalNumericalPredictionReadout) : Prop :=
  PhysicalValidatedNumericalEvidenceAt readout ∧
    readout.source = .zabuskyKruskal1965 ∧
      readout.method = .rectangularMeshPeriodicKdV ∧
        (readout.application = .zkPeriodicSolitonTrain ∨
          readout.application = .zkPhaseFocusedNearRecurrence) ∧
          readout.spatialPeriod = 2 ∧
            0 < readout.spatialMeshSpacing ∧
              0 < readout.timeStep ∧
                readout.dispersionParameter = 22 / 1000 ∧
                  readout.periodicBoundaryConditions = true ∧
                    readout.cosineInitialProfile = true ∧
                      readout.nonlinearKdVTermRetained = true ∧
                        readout.dispersiveKdVTermRetained = true ∧
                          readout.rectangularMeshUsed = true ∧
                            readout.numericalStabilityChecked = true ∧
                              readout.discreteMomentumDrift = 0 ∧
                                readout.numericalEnergyTolerance = 1 / 100000 ∧
                                  |readout.numericalEnergyDrift| ≤
                                      readout.numericalEnergyTolerance ∧
                                    7 ≤ readout.pulseCount ∧
                                      readout.comparedPulseCount = 7 ∧
                                        0 < readout.solitonWidthTolerance ∧
                                          |readout.solitonWidthResidual| ≤
                                              readout.solitonWidthTolerance ∧
                                            0 < readout.solitonVelocityTolerance ∧
                                              |readout.solitonVelocityResidual| ≤
                                                  readout.solitonVelocityTolerance ∧
                                                readout.isolatedSechSquaredProfileCalculated =
                                                    true ∧
                                                  readout.pulseWidthsAndVelocitiesCompared =
                                                      true ∧
                                                    readout.nonlinearCollisionObserved =
                                                        true ∧
                                                      readout.pulseIdentityRecoveredAfterCollision =
                                                          true ∧
                                                        readout.exactMultisolitonSolutionEstablished =
                                                            false ∧
                                                          readout.exactFullStateRecurrenceEstablished =
                                                              false ∧
                                                            readout.asymptoticThermalizationExcluded =
                                                                false ∧
                                                              readout.discreteChainIdentifiedWithContinuumKdV =
                                                                false

def PhysicalZabuskyKruskalSolitonTrainAt
    (readout : PhysicalNumericalPredictionReadout) : Prop :=
  PhysicalZabuskyKruskalPeriodicKdVAt readout ∧
    readout.application = .zkPeriodicSolitonTrain ∧
      readout.observable = .solitonWidthsAndVelocities ∧
        readout.collisionPhaseShift ≠ 0

def PhysicalZabuskyKruskalNearRecurrenceAt
    (readout : PhysicalNumericalPredictionReadout) : Prop :=
  PhysicalZabuskyKruskalPeriodicKdVAt readout ∧
    readout.application = .zkPhaseFocusedNearRecurrence ∧
      readout.observable = .periodicWaveProfile ∧
        0 < readout.recurrenceTimeInBreakdownPeriods ∧
          0 < readout.profileReturnTolerance ∧
            |readout.firstProfileResidual| ≤
                readout.profileReturnTolerance ∧
              readout.firstProfileResidual <
                readout.secondProfileResidual

def PhysicalCreutzSU2HeatBathUpdateAt
    (readout : PhysicalNumericalPredictionReadout) : Prop :=
  readout.source = .creutz1980 ∧
    readout.method = .fullGroupSU2SingleLinkHeatBath ∧
      readout.gaugeColorCount = 2 ∧
        readout.spacetimeDimension = 4 ∧
          readout.pureSU2GaugeTheorySelected = true ∧
            readout.fourDimensionalHypercubicLatticeSelected = true ∧
              readout.periodicBoundaryConditions = true ∧
                readout.latticeSiteCount =
                    readout.latticeExtent ^ readout.spacetimeDimension ∧
                  0 < readout.inverseTemperature ∧
                    0 < readout.latticeSpacing ∧
                      readout.fullGroupHeatBathUsed = true ∧
                        readout.groupSupportFraction = 1 ∧
                          readout.singleLinkConditionalBoltzmannUpdate = true ∧
                            readout.conditionalBoltzmannResidual = 0 ∧
                              readout.detailedBalanceResidual = 0

def PhysicalCreutzFiniteHeatBathEquilibriumAt
    (readout : PhysicalNumericalPredictionReadout) : Prop :=
  PhysicalCreutzSU2HeatBathUpdateAt readout ∧
    0 < readout.completedHeatBathSweepCount ∧
      readout.orderedStartCompared = true ∧
        readout.randomStartCompared = true ∧
          0 < readout.startAgreementTolerance ∧
            |readout.orderedStartPlaquette -
                readout.randomStartPlaquette| ≤
              readout.startAgreementTolerance ∧
                readout.finiteRunEquilibrationChecked = true

def PhysicalCreutzHeatBathPlaquetteAt
    (readout : PhysicalNumericalPredictionReadout) : Prop :=
  PhysicalValidatedNumericalEvidenceAt readout ∧
    PhysicalCreutzFiniteHeatBathEquilibriumAt readout ∧
      readout.application = .creutzHeatBathPlaquette ∧
        readout.observable = .averagePlaquette ∧
          readout.plaquetteGaugeInvariant = true

def PhysicalCreutzFiniteWilsonLoopFitAt
    (readout : PhysicalNumericalPredictionReadout) : Prop :=
  PhysicalValidatedNumericalEvidenceAt readout ∧
    PhysicalCreutzFiniteHeatBathEquilibriumAt readout ∧
      readout.application = .creutzFiniteWilsonLoopFit ∧
        readout.observable = .selectedSquareWilsonLoop ∧
          readout.plaquetteGaugeInvariant = true ∧
            readout.wilsonLoopGaugeInvariant = true ∧
              readout.latticeExtent = 10 ∧
                readout.comparisonLatticeExtent = 8 ∧
                  0 < readout.selectedLoopSide ∧
                    readout.selectedLoopSide ≤
                      readout.maximumControlledLoopSide ∧
                      readout.maximumControlledLoopSide = 5 ∧
                        2 * readout.selectedLoopSide ≤ readout.latticeExtent ∧
                          readout.selectedLoopArea =
                              readout.selectedLoopSide ^ 2 ∧
                            readout.finiteSizeComparisonPerformed = true ∧
                              0 < readout.finiteSizeTolerance ∧
                                |readout.finiteSizeLoopDiscrepancy| ≤
                                    readout.finiteSizeTolerance ∧
                                  readout.selectedLoopFitPerformed = true ∧
                                    0 < readout.loopFitTolerance ∧
                                      |readout.loopFitResidual| ≤
                                          readout.loopFitTolerance ∧
                                        0 < readout.fittedStringTension ∧
                                          0 < readout.samplingStandardError ∧
                                            |readout.selectedSampleMean -
                                                readout.exactPathIntegralValue| ≤
                                              readout.samplingStandardError ∧
                                                0 < readout.continuumConfinementResidual ∧
                                                  0 < readout.continuumMassGapResidual ∧
                                                    readout.infiniteVolumeLimitTaken =
                                                        false ∧
                                                      readout.continuumExtrapolationPerformed =
                                                        false

def PhysicalSourceValidatedNumericalPredictionAt
    (source : PhysicalNumericalPredictionSource)
    (readout : PhysicalNumericalPredictionReadout) : Prop :=
  readout.source = source ∧
    match source with
    | .fermiPastaUlam1955 => PhysicalFPUFiniteChainRunAt readout
    | .zabuskyKruskal1965 => PhysicalZabuskyKruskalPeriodicKdVAt readout
    | .creutz1980 =>
        PhysicalCreutzHeatBathPlaquetteAt readout ∨
          PhysicalCreutzFiniteWilsonLoopFitAt readout

def physicalNumericalPredictionInterpretationPossibility :
    PossibilityStatusContext
      PhysicalNumericalPredictionInterpretiveClaim
      PhysicalNumericalPredictionSource where
  consideredPossibleAt := fun _ _ => True

def physicalNumericalPredictionInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalNumericalPredictionInterpretiveClaim
      PhysicalNumericalPredictionSource where
  establishedAt := fun claim _ =>
    claim = .selectedValidatedNumericalPredictionIsEstablished

def physicalNumericalMissingObservableReliabilityControl :=
  { physicalFermiPastaUlam1955QuadraticModalReturnReadout with
    observableSpecificReliabilityEstablished := false }

def physicalFPUMissingFixedEndpointsControl :=
  { physicalFermiPastaUlam1955QuadraticModalReturnReadout with
    fixedEndpoints := false }

def physicalFPUTooManyParticlesControl :=
  { physicalFermiPastaUlam1955QuadraticModalReturnReadout with
    particleCount := 65 }

def physicalFPUWrongForceFamilyControl :=
  { physicalFermiPastaUlam1955QuadraticModalReturnReadout with
    quadraticForceSelected := false
    cubicForceSelected := true }

def physicalFPUEnergyMonitorFailedControl :=
  { physicalFermiPastaUlam1955QuadraticModalReturnReadout with
    totalEnergyRelativeDrift := 1 / 20 }

def physicalFPULinearControlFailedControl :=
  { physicalFermiPastaUlam1955QuadraticModalReturnReadout with
    linearControlRelativeError := 1 / 20 }

def physicalFPUWrongModeToleranceControl :=
  { physicalFermiPastaUlam1955QuadraticModalReturnReadout with
    firstModeRelativeTolerance := 1 / 10 }

def physicalFPUFullStateRecurrenceClaimedControl :=
  { physicalFermiPastaUlam1955QuadraticModalReturnReadout with
    exactFullStateRecurrenceEstablished := true }

def physicalFPUContinuumKdVIdentificationClaimedControl :=
  { physicalFermiPastaUlam1955QuadraticModalReturnReadout with
    discreteChainIdentifiedWithContinuumKdV := true }

def physicalZKMissingNonlinearTermControl :=
  { physicalZabuskyKruskal1965PeriodicSolitonReadout with
    nonlinearKdVTermRetained := false }

def physicalZKMissingDispersionControl :=
  { physicalZabuskyKruskal1965PeriodicSolitonReadout with
    dispersiveKdVTermRetained := false }

def physicalZKWrongSpatialPeriodControl :=
  { physicalZabuskyKruskal1965PeriodicSolitonReadout with
    spatialPeriod := 3 }

def physicalZKMissingCosineInitialProfileControl :=
  { physicalZabuskyKruskal1965PeriodicSolitonReadout with
    cosineInitialProfile := false }

def physicalZKMissingPeriodicBoundaryControl :=
  { physicalZabuskyKruskal1965PeriodicSolitonReadout with
    periodicBoundaryConditions := false }

def physicalZKEnergyCheckFailedControl :=
  { physicalZabuskyKruskal1965PeriodicSolitonReadout with
    numericalEnergyDrift := 1 / 10000 }

def physicalZKMissingPulseComparisonControl :=
  { physicalZabuskyKruskal1965PeriodicSolitonReadout with
    pulseWidthsAndVelocitiesCompared := false }

def physicalZKWrongPulseWidthControl :=
  { physicalZabuskyKruskal1965PeriodicSolitonReadout with
    solitonWidthResidual := 1 / 10 }

def physicalZKMissingCollisionIdentityControl :=
  { physicalZabuskyKruskal1965PeriodicSolitonReadout with
    pulseIdentityRecoveredAfterCollision := false }

def physicalZKMissingCollisionPhaseShiftControl :=
  { physicalZabuskyKruskal1965PeriodicSolitonReadout with
    collisionPhaseShift := 0 }

def physicalZKExactMultisolitonSolutionClaimedControl :=
  { physicalZabuskyKruskal1965PeriodicSolitonReadout with
    exactMultisolitonSolutionEstablished := true }

def physicalZKExactFullStateRecurrenceClaimedControl :=
  { physicalZabuskyKruskal1965PhaseFocusedRecurrenceReadout with
    exactFullStateRecurrenceEstablished := true }

def physicalCreutzRestrictedGroupSupportControl :=
  { physicalCreutz1980HeatBathPlaquetteReadout with
    groupSupportFraction := 1 / 2 }

def physicalCreutzWrongGaugeGroupControl :=
  { physicalCreutz1980HeatBathPlaquetteReadout with
    gaugeColorCount := 3 }

def physicalCreutzFailedConditionalBoltzmannControl :=
  { physicalCreutz1980HeatBathPlaquetteReadout with
    conditionalBoltzmannResidual := 1 / 10 }

def physicalCreutzFailedDetailedBalanceControl :=
  { physicalCreutz1980HeatBathPlaquetteReadout with
    detailedBalanceResidual := 1 / 10 }

def physicalCreutzUnconvergedFiniteRunControl :=
  { physicalCreutz1980HeatBathPlaquetteReadout with
    orderedStartPlaquette := 1 / 5
    randomStartPlaquette := 4 / 5
    finiteRunEquilibrationChecked := false }

def physicalCreutzMissingOrderedStartControl :=
  { physicalCreutz1980HeatBathPlaquetteReadout with
    orderedStartCompared := false }

def physicalCreutzMissingRandomStartControl :=
  { physicalCreutz1980HeatBathPlaquetteReadout with
    randomStartCompared := false }

def physicalCreutzGaugeVariantPlaquetteControl :=
  { physicalCreutz1980HeatBathPlaquetteReadout with
    plaquetteGaugeInvariant := false }

def physicalCreutzGaugeVariantWilsonLoopControl :=
  { physicalCreutz1980FiniteWilsonLoopFitReadout with
    wilsonLoopGaugeInvariant := false }

def physicalCreutzUncontrolledLoopSideControl :=
  { physicalCreutz1980FiniteWilsonLoopFitReadout with
    selectedLoopSide := 6
    selectedLoopArea := 36 }

def physicalCreutzMissingFiniteSizeComparisonControl :=
  { physicalCreutz1980FiniteWilsonLoopFitReadout with
    finiteSizeComparisonPerformed := false }

def physicalCreutzZeroFittedStringTensionControl :=
  { physicalCreutz1980FiniteWilsonLoopFitReadout with
    fittedStringTension := 0 }

def physicalCreutzExactFiniteSampleControl :=
  { physicalCreutz1980FiniteWilsonLoopFitReadout with
    exactPathIntegralValue := 1 / 4 }

def physicalCreutzContinuumConfinementClaimedControl :=
  { physicalCreutz1980FiniteWilsonLoopFitReadout with
    continuumConfinementResidual := 0 }

def physicalCreutzContinuumMassGapClaimedControl :=
  { physicalCreutz1980FiniteWilsonLoopFitReadout with
    continuumMassGapResidual := 0 }

def physicalCreutzContinuumExtrapolationClaimedControl :=
  { physicalCreutz1980FiniteWilsonLoopFitReadout with
    continuumExtrapolationPerformed := true }

theorem physical_fpu_quadratic_chain_numerical_prediction_is_nonvacuous :
    PhysicalFPUQuadraticModalReturnAt
      physicalFermiPastaUlam1955QuadraticModalReturnReadout := by
  have validated :
      PhysicalValidatedNumericalEvidenceAt
        physicalFermiPastaUlam1955QuadraticModalReturnReadout := by
    refine ⟨selected_semantics_calculation_realizes_nonvacuous_validated_route.2,
      ?_⟩
    norm_num [physicalFermiPastaUlam1955QuadraticModalReturnReadout]
  refine ⟨⟨validated, ?_⟩, ?_⟩ <;>
    norm_num [physicalFermiPastaUlam1955QuadraticModalReturnReadout]

theorem physical_fpu_cubic_chain_numerical_prediction_is_nonvacuous :
    PhysicalFPUNonquadraticModeExchangeAt
      physicalFermiPastaUlam1955CubicModeExchangeReadout := by
  have validated :
      PhysicalValidatedNumericalEvidenceAt
        physicalFermiPastaUlam1955CubicModeExchangeReadout := by
    refine ⟨selected_semantics_calculation_realizes_nonvacuous_validated_route.2,
      ?_⟩
    norm_num [physicalFermiPastaUlam1955CubicModeExchangeReadout,
      physicalFermiPastaUlam1955QuadraticModalReturnReadout]
  refine ⟨⟨validated, ?_⟩, ?_⟩ <;>
    norm_num [physicalFermiPastaUlam1955CubicModeExchangeReadout,
      physicalFermiPastaUlam1955QuadraticModalReturnReadout]

theorem physical_fpu_broken_linear_chain_numerical_prediction_is_nonvacuous :
    PhysicalFPUNonquadraticModeExchangeAt
      physicalFermiPastaUlam1955BrokenLinearModeExchangeReadout := by
  have validated :
      PhysicalValidatedNumericalEvidenceAt
        physicalFermiPastaUlam1955BrokenLinearModeExchangeReadout := by
    refine ⟨selected_semantics_calculation_realizes_nonvacuous_validated_route.2,
      ?_⟩
    norm_num [physicalFermiPastaUlam1955BrokenLinearModeExchangeReadout,
      physicalFermiPastaUlam1955QuadraticModalReturnReadout]
  refine ⟨⟨validated, ?_⟩, ?_⟩ <;>
    norm_num [physicalFermiPastaUlam1955BrokenLinearModeExchangeReadout,
      physicalFermiPastaUlam1955QuadraticModalReturnReadout]

theorem physical_zabusky_kruskal_soliton_run_is_nonvacuous :
    PhysicalZabuskyKruskalSolitonTrainAt
      physicalZabuskyKruskal1965PeriodicSolitonReadout := by
  have validated :
      PhysicalValidatedNumericalEvidenceAt
        physicalZabuskyKruskal1965PeriodicSolitonReadout := by
    refine ⟨selected_semantics_calculation_realizes_nonvacuous_validated_route.2,
      ?_⟩
    norm_num [physicalZabuskyKruskal1965PeriodicSolitonReadout,
      physicalFermiPastaUlam1955QuadraticModalReturnReadout]
  refine ⟨⟨validated, ?_⟩, ?_⟩ <;>
    norm_num [physicalZabuskyKruskal1965PeriodicSolitonReadout,
      physicalFermiPastaUlam1955QuadraticModalReturnReadout]

theorem physical_zabusky_kruskal_near_recurrence_is_nonvacuous :
    PhysicalZabuskyKruskalNearRecurrenceAt
      physicalZabuskyKruskal1965PhaseFocusedRecurrenceReadout := by
  have validated :
      PhysicalValidatedNumericalEvidenceAt
        physicalZabuskyKruskal1965PhaseFocusedRecurrenceReadout := by
    refine ⟨selected_semantics_calculation_realizes_nonvacuous_validated_route.2,
      ?_⟩
    norm_num [physicalZabuskyKruskal1965PhaseFocusedRecurrenceReadout,
      physicalZabuskyKruskal1965PeriodicSolitonReadout,
      physicalFermiPastaUlam1955QuadraticModalReturnReadout]
  refine ⟨⟨validated, ?_⟩, ?_⟩ <;>
    norm_num [physicalZabuskyKruskal1965PhaseFocusedRecurrenceReadout,
      physicalZabuskyKruskal1965PeriodicSolitonReadout,
      physicalFermiPastaUlam1955QuadraticModalReturnReadout]

theorem physical_creutz_heat_bath_plaquette_prediction_is_nonvacuous :
    PhysicalCreutzHeatBathPlaquetteAt
      physicalCreutz1980HeatBathPlaquetteReadout := by
  have validated :
      PhysicalValidatedNumericalEvidenceAt
        physicalCreutz1980HeatBathPlaquetteReadout := by
    refine ⟨selected_semantics_calculation_realizes_nonvacuous_validated_route.2,
      ?_⟩
    norm_num [physicalCreutz1980HeatBathPlaquetteReadout,
      physicalFermiPastaUlam1955QuadraticModalReturnReadout]
  refine ⟨validated, ?_⟩
  norm_num [PhysicalCreutzFiniteHeatBathEquilibriumAt,
    PhysicalCreutzSU2HeatBathUpdateAt,
    physicalCreutz1980HeatBathPlaquetteReadout,
    physicalFermiPastaUlam1955QuadraticModalReturnReadout]

theorem physical_creutz_finite_wilson_loop_fit_is_nonvacuous :
    PhysicalCreutzFiniteWilsonLoopFitAt
      physicalCreutz1980FiniteWilsonLoopFitReadout := by
  have validated :
      PhysicalValidatedNumericalEvidenceAt
        physicalCreutz1980FiniteWilsonLoopFitReadout := by
    refine ⟨selected_semantics_calculation_realizes_nonvacuous_validated_route.2,
      ?_⟩
    norm_num [physicalCreutz1980FiniteWilsonLoopFitReadout,
      physicalCreutz1980HeatBathPlaquetteReadout,
      physicalFermiPastaUlam1955QuadraticModalReturnReadout]
  refine ⟨validated, ?_⟩
  norm_num [PhysicalCreutzFiniteHeatBathEquilibriumAt,
    PhysicalCreutzSU2HeatBathUpdateAt,
    physicalCreutz1980FiniteWilsonLoopFitReadout,
    physicalCreutz1980HeatBathPlaquetteReadout,
    physicalFermiPastaUlam1955QuadraticModalReturnReadout]

theorem fpu_quadratic_modal_return_requires_fixed_endpoints_and_one_percent_control :
    PhysicalFPUQuadraticModalReturnAt
        physicalFermiPastaUlam1955QuadraticModalReturnReadout ∧
      physicalFermiPastaUlam1955QuadraticModalReturnReadout.particleCount =
          32 ∧
        physicalFermiPastaUlam1955QuadraticModalReturnReadout.firstModeRelativeTolerance =
            1 / 100 ∧
          physicalFermiPastaUlam1955QuadraticModalReturnReadout.firstModeReturnEnergy =
              99 ∧
            ¬PhysicalFPUQuadraticModalReturnAt
                physicalFPUMissingFixedEndpointsControl ∧
              ¬PhysicalFPUQuadraticModalReturnAt
                  physicalFPUTooManyParticlesControl ∧
                ¬PhysicalFPUQuadraticModalReturnAt
                  physicalFPUWrongModeToleranceControl := by
  refine ⟨physical_fpu_quadratic_chain_numerical_prediction_is_nonvacuous,
    rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalFPUQuadraticModalReturnAt, PhysicalFPUFiniteChainRunAt,
      physicalFPUMissingFixedEndpointsControl, physicalFPUTooManyParticlesControl,
      physicalFPUWrongModeToleranceControl,
      physicalFermiPastaUlam1955QuadraticModalReturnReadout]

theorem fpu_quadratic_cubic_and_broken_linear_forces_are_distinct :
    PhysicalFPUQuadraticModalReturnAt
        physicalFermiPastaUlam1955QuadraticModalReturnReadout ∧
      PhysicalFPUNonquadraticModeExchangeAt
          physicalFermiPastaUlam1955CubicModeExchangeReadout ∧
        PhysicalFPUNonquadraticModeExchangeAt
            physicalFermiPastaUlam1955BrokenLinearModeExchangeReadout ∧
          physicalFermiPastaUlam1955QuadraticModalReturnReadout.quadraticForceSelected =
              true ∧
            physicalFermiPastaUlam1955CubicModeExchangeReadout.cubicForceSelected =
                true ∧
              physicalFermiPastaUlam1955BrokenLinearModeExchangeReadout.brokenLinearForceSelected =
                  true ∧
                ¬PhysicalFPUQuadraticModalReturnAt
                    physicalFPUWrongForceFamilyControl := by
  refine
    ⟨physical_fpu_quadratic_chain_numerical_prediction_is_nonvacuous,
      physical_fpu_cubic_chain_numerical_prediction_is_nonvacuous,
      physical_fpu_broken_linear_chain_numerical_prediction_is_nonvacuous,
      rfl, rfl, rfl, ?_⟩
  simp [PhysicalFPUQuadraticModalReturnAt, PhysicalFPUFiniteChainRunAt,
    physicalFPUWrongForceFamilyControl,
    physicalFermiPastaUlam1955QuadraticModalReturnReadout]

theorem fpu_energy_monitor_and_linear_control_are_independent :
    PhysicalFPUQuadraticModalReturnAt
        physicalFermiPastaUlam1955QuadraticModalReturnReadout ∧
      physicalFermiPastaUlam1955QuadraticModalReturnReadout.totalEnergyRelativeDrift =
          1 / 1000 ∧
        physicalFermiPastaUlam1955QuadraticModalReturnReadout.linearControlRelativeError =
            1 / 100 ∧
          ¬PhysicalFPUQuadraticModalReturnAt
              physicalFPUEnergyMonitorFailedControl ∧
            ¬PhysicalFPUQuadraticModalReturnAt
                physicalFPULinearControlFailedControl ∧
              ¬PhysicalValidatedNumericalEvidenceAt
                physicalNumericalMissingObservableReliabilityControl := by
  refine ⟨physical_fpu_quadratic_chain_numerical_prediction_is_nonvacuous,
    rfl, rfl, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalFPUQuadraticModalReturnAt, PhysicalFPUFiniteChainRunAt,
      PhysicalValidatedNumericalEvidenceAt,
      physicalFPUEnergyMonitorFailedControl, physicalFPULinearControlFailedControl,
      physicalNumericalMissingObservableReliabilityControl,
      physicalFermiPastaUlam1955QuadraticModalReturnReadout]

theorem fpu_one_percent_modal_return_does_not_establish_exact_state_recurrence :
    PhysicalFPUQuadraticModalReturnAt
        physicalFermiPastaUlam1955QuadraticModalReturnReadout ∧
      physicalFermiPastaUlam1955QuadraticModalReturnReadout.reportedFullStateResidual =
          1 ∧
        physicalFermiPastaUlam1955QuadraticModalReturnReadout.exactFullStateRecurrenceEstablished =
            false ∧
          ¬PhysicalFPUQuadraticModalReturnAt
              physicalFPUFullStateRecurrenceClaimedControl := by
  refine ⟨physical_fpu_quadratic_chain_numerical_prediction_is_nonvacuous,
    rfl, rfl, ?_⟩
  norm_num [PhysicalFPUQuadraticModalReturnAt, PhysicalFPUFiniteChainRunAt,
    physicalFPUFullStateRecurrenceClaimedControl,
    physicalFermiPastaUlam1955QuadraticModalReturnReadout]

theorem fpu_selected_nonequipartition_permits_later_thermalization :
    PhysicalFPUQuadraticModalReturnAt
        physicalFermiPastaUlam1955QuadraticModalReturnReadout ∧
      physicalFermiPastaUlam1955QuadraticModalReturnReadout.reportedEquipartitionDeficit =
          1 ∧
        physicalFermiPastaUlam1955QuadraticModalReturnReadout.laterEquipartitionDeficit =
            0 ∧
          physicalFermiPastaUlam1955QuadraticModalReturnReadout.asymptoticThermalizationExcluded =
            false :=
  ⟨physical_fpu_quadratic_chain_numerical_prediction_is_nonvacuous,
    rfl, rfl, rfl⟩

theorem fpu_discrete_particle_chain_does_not_automatically_establish_continuum_kdv :
    PhysicalFPUQuadraticModalReturnAt
        physicalFermiPastaUlam1955QuadraticModalReturnReadout ∧
      physicalFermiPastaUlam1955QuadraticModalReturnReadout.discreteChainIdentifiedWithContinuumKdV =
          false ∧
        ¬PhysicalFPUQuadraticModalReturnAt
            physicalFPUContinuumKdVIdentificationClaimedControl := by
  refine ⟨physical_fpu_quadratic_chain_numerical_prediction_is_nonvacuous,
    rfl, ?_⟩
  norm_num [PhysicalFPUQuadraticModalReturnAt, PhysicalFPUFiniteChainRunAt,
    physicalFPUContinuumKdVIdentificationClaimedControl,
    physicalFermiPastaUlam1955QuadraticModalReturnReadout]

theorem zk_periodic_kdv_requires_both_nonlinearity_and_dispersion :
    PhysicalZabuskyKruskalSolitonTrainAt
        physicalZabuskyKruskal1965PeriodicSolitonReadout ∧
      physicalZabuskyKruskal1965PeriodicSolitonReadout.dispersionParameter =
          22 / 1000 ∧
        ¬PhysicalZabuskyKruskalSolitonTrainAt
            physicalZKMissingNonlinearTermControl ∧
          ¬PhysicalZabuskyKruskalSolitonTrainAt
              physicalZKMissingDispersionControl := by
  refine ⟨physical_zabusky_kruskal_soliton_run_is_nonvacuous,
    rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalZabuskyKruskalSolitonTrainAt,
      PhysicalZabuskyKruskalPeriodicKdVAt,
      physicalZKMissingNonlinearTermControl,
      physicalZKMissingDispersionControl,
      physicalZabuskyKruskal1965PeriodicSolitonReadout,
      physicalFermiPastaUlam1955QuadraticModalReturnReadout]

theorem zk_periodic_initial_condition_requires_the_cosine_phase_and_spatial_period :
    PhysicalZabuskyKruskalSolitonTrainAt
        physicalZabuskyKruskal1965PeriodicSolitonReadout ∧
      physicalZabuskyKruskal1965PeriodicSolitonReadout.spatialPeriod = 2 ∧
        physicalZabuskyKruskal1965PeriodicSolitonReadout.cosineInitialProfile =
            true ∧
          ¬PhysicalZabuskyKruskalSolitonTrainAt
              physicalZKWrongSpatialPeriodControl ∧
            ¬PhysicalZabuskyKruskalSolitonTrainAt
                physicalZKMissingCosineInitialProfileControl ∧
              ¬PhysicalZabuskyKruskalSolitonTrainAt
                  physicalZKMissingPeriodicBoundaryControl := by
  refine ⟨physical_zabusky_kruskal_soliton_run_is_nonvacuous,
    rfl, rfl, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalZabuskyKruskalSolitonTrainAt,
      PhysicalZabuskyKruskalPeriodicKdVAt,
      physicalZKWrongSpatialPeriodControl,
      physicalZKMissingCosineInitialProfileControl,
      physicalZKMissingPeriodicBoundaryControl,
      physicalZabuskyKruskal1965PeriodicSolitonReadout,
      physicalFermiPastaUlam1955QuadraticModalReturnReadout]

theorem zk_exact_momentum_conservation_does_not_make_energy_conservation_exact :
    PhysicalZabuskyKruskalSolitonTrainAt
        physicalZabuskyKruskal1965PeriodicSolitonReadout ∧
      physicalZabuskyKruskal1965PeriodicSolitonReadout.discreteMomentumDrift =
          0 ∧
        physicalZabuskyKruskal1965PeriodicSolitonReadout.numericalEnergyDrift =
            1 / 100000 ∧
          physicalZabuskyKruskal1965PeriodicSolitonReadout.numericalEnergyDrift ≠
              0 ∧
            ¬PhysicalZabuskyKruskalSolitonTrainAt
                physicalZKEnergyCheckFailedControl := by
  refine ⟨physical_zabusky_kruskal_soliton_run_is_nonvacuous,
    rfl, rfl, ?_, ?_⟩ <;>
    norm_num [PhysicalZabuskyKruskalSolitonTrainAt,
      PhysicalZabuskyKruskalPeriodicKdVAt,
      physicalZKEnergyCheckFailedControl,
      physicalZabuskyKruskal1965PeriodicSolitonReadout,
      physicalFermiPastaUlam1955QuadraticModalReturnReadout]

theorem zk_soliton_width_velocity_and_collision_identity_require_independent_checks :
    PhysicalZabuskyKruskalSolitonTrainAt
        physicalZabuskyKruskal1965PeriodicSolitonReadout ∧
      physicalZabuskyKruskal1965PeriodicSolitonReadout.pulseCount = 8 ∧
        physicalZabuskyKruskal1965PeriodicSolitonReadout.comparedPulseCount =
            7 ∧
          physicalZabuskyKruskal1965PeriodicSolitonReadout.collisionPhaseShift =
              1 / 10 ∧
            ¬PhysicalZabuskyKruskalSolitonTrainAt
                physicalZKMissingPulseComparisonControl ∧
              ¬PhysicalZabuskyKruskalSolitonTrainAt
                  physicalZKWrongPulseWidthControl ∧
                ¬PhysicalZabuskyKruskalSolitonTrainAt
                    physicalZKMissingCollisionIdentityControl ∧
                  ¬PhysicalZabuskyKruskalSolitonTrainAt
                      physicalZKMissingCollisionPhaseShiftControl := by
  refine ⟨physical_zabusky_kruskal_soliton_run_is_nonvacuous,
    rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalZabuskyKruskalSolitonTrainAt,
      PhysicalZabuskyKruskalPeriodicKdVAt,
      physicalZKMissingPulseComparisonControl,
      physicalZKWrongPulseWidthControl,
      physicalZKMissingCollisionIdentityControl,
      physicalZKMissingCollisionPhaseShiftControl,
      physicalZabuskyKruskal1965PeriodicSolitonReadout,
      physicalFermiPastaUlam1955QuadraticModalReturnReadout]

theorem zk_phase_focusing_near_recurrence_does_not_establish_exact_recurrence :
    PhysicalZabuskyKruskalNearRecurrenceAt
        physicalZabuskyKruskal1965PhaseFocusedRecurrenceReadout ∧
      physicalZabuskyKruskal1965PhaseFocusedRecurrenceReadout.recurrenceTimeInBreakdownPeriods =
          304 / 10 ∧
        physicalZabuskyKruskal1965PhaseFocusedRecurrenceReadout.firstProfileResidual =
            1 / 100 ∧
          physicalZabuskyKruskal1965PhaseFocusedRecurrenceReadout.secondProfileResidual =
              2 / 100 ∧
            physicalZabuskyKruskal1965PhaseFocusedRecurrenceReadout.exactFullStateRecurrenceEstablished =
                false ∧
              ¬PhysicalZabuskyKruskalNearRecurrenceAt
                  physicalZKExactFullStateRecurrenceClaimedControl := by
  refine ⟨physical_zabusky_kruskal_near_recurrence_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_⟩
  norm_num [PhysicalZabuskyKruskalNearRecurrenceAt,
    PhysicalZabuskyKruskalPeriodicKdVAt,
    physicalZKExactFullStateRecurrenceClaimedControl,
    physicalZabuskyKruskal1965PhaseFocusedRecurrenceReadout,
    physicalZabuskyKruskal1965PeriodicSolitonReadout,
    physicalFermiPastaUlam1955QuadraticModalReturnReadout]

theorem zk_soliton_computation_does_not_establish_exact_multisoliton_integrability :
    PhysicalZabuskyKruskalSolitonTrainAt
        physicalZabuskyKruskal1965PeriodicSolitonReadout ∧
      physicalZabuskyKruskal1965PeriodicSolitonReadout.exactMultisolitonSolutionEstablished =
          false ∧
        physicalZabuskyKruskal1965PeriodicSolitonReadout.discreteChainIdentifiedWithContinuumKdV =
            false ∧
          ¬PhysicalZabuskyKruskalSolitonTrainAt
              physicalZKExactMultisolitonSolutionClaimedControl := by
  refine ⟨physical_zabusky_kruskal_soliton_run_is_nonvacuous,
    rfl, rfl, ?_⟩
  norm_num [PhysicalZabuskyKruskalSolitonTrainAt,
    PhysicalZabuskyKruskalPeriodicKdVAt,
    physicalZKExactMultisolitonSolutionClaimedControl,
    physicalZabuskyKruskal1965PeriodicSolitonReadout,
    physicalFermiPastaUlam1955QuadraticModalReturnReadout]

theorem creutz_heat_bath_requires_full_su2_support_and_conditional_boltzmann_sampling :
    PhysicalCreutzHeatBathPlaquetteAt
        physicalCreutz1980HeatBathPlaquetteReadout ∧
      physicalCreutz1980HeatBathPlaquetteReadout.gaugeColorCount = 2 ∧
        physicalCreutz1980HeatBathPlaquetteReadout.spacetimeDimension = 4 ∧
          physicalCreutz1980HeatBathPlaquetteReadout.latticeSiteCount = 10000 ∧
            physicalCreutz1980HeatBathPlaquetteReadout.groupSupportFraction =
                1 ∧
              ¬PhysicalCreutzSU2HeatBathUpdateAt
                  physicalCreutzWrongGaugeGroupControl ∧
                ¬PhysicalCreutzSU2HeatBathUpdateAt
                    physicalCreutzRestrictedGroupSupportControl ∧
                  ¬PhysicalCreutzSU2HeatBathUpdateAt
                      physicalCreutzFailedConditionalBoltzmannControl ∧
                    ¬PhysicalCreutzSU2HeatBathUpdateAt
                        physicalCreutzFailedDetailedBalanceControl := by
  refine ⟨physical_creutz_heat_bath_plaquette_prediction_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalCreutzSU2HeatBathUpdateAt,
      physicalCreutzWrongGaugeGroupControl,
      physicalCreutzRestrictedGroupSupportControl,
      physicalCreutzFailedConditionalBoltzmannControl,
      physicalCreutzFailedDetailedBalanceControl,
      physicalCreutz1980HeatBathPlaquetteReadout,
      physicalFermiPastaUlam1955QuadraticModalReturnReadout]

theorem creutz_detailed_balance_does_not_by_itself_establish_finite_run_equilibrium :
    PhysicalCreutzSU2HeatBathUpdateAt
        physicalCreutzUnconvergedFiniteRunControl ∧
      physicalCreutzUnconvergedFiniteRunControl.detailedBalanceResidual = 0 ∧
        ¬PhysicalCreutzFiniteHeatBathEquilibriumAt
            physicalCreutzUnconvergedFiniteRunControl := by
  constructor
  · norm_num [PhysicalCreutzSU2HeatBathUpdateAt,
      physicalCreutzUnconvergedFiniteRunControl,
      physicalCreutz1980HeatBathPlaquetteReadout,
      physicalFermiPastaUlam1955QuadraticModalReturnReadout]
  · refine ⟨rfl, ?_⟩
    norm_num [PhysicalCreutzFiniteHeatBathEquilibriumAt,
      physicalCreutzUnconvergedFiniteRunControl,
      physicalCreutz1980HeatBathPlaquetteReadout,
      physicalFermiPastaUlam1955QuadraticModalReturnReadout]

theorem creutz_independent_ordered_random_starts_are_a_separate_convergence_check :
    PhysicalCreutzHeatBathPlaquetteAt
        physicalCreutz1980HeatBathPlaquetteReadout ∧
      physicalCreutz1980HeatBathPlaquetteReadout.orderedStartPlaquette =
          49 / 100 ∧
        physicalCreutz1980HeatBathPlaquetteReadout.randomStartPlaquette =
            51 / 100 ∧
          ¬PhysicalCreutzFiniteHeatBathEquilibriumAt
              physicalCreutzMissingOrderedStartControl ∧
            ¬PhysicalCreutzFiniteHeatBathEquilibriumAt
                physicalCreutzMissingRandomStartControl ∧
              ¬PhysicalCreutzHeatBathPlaquetteAt
                  physicalCreutzGaugeVariantPlaquetteControl := by
  refine ⟨physical_creutz_heat_bath_plaquette_prediction_is_nonvacuous,
    rfl, rfl, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalCreutzFiniteHeatBathEquilibriumAt,
      PhysicalCreutzHeatBathPlaquetteAt,
      physicalCreutzMissingOrderedStartControl,
      physicalCreutzMissingRandomStartControl,
      physicalCreutzGaugeVariantPlaquetteControl,
      physicalCreutz1980HeatBathPlaquetteReadout,
      physicalFermiPastaUlam1955QuadraticModalReturnReadout]

theorem creutz_finite_wilson_loop_fit_requires_gauge_invariance_and_size_control :
    PhysicalCreutzFiniteWilsonLoopFitAt
        physicalCreutz1980FiniteWilsonLoopFitReadout ∧
      physicalCreutz1980FiniteWilsonLoopFitReadout.selectedLoopSide = 5 ∧
        physicalCreutz1980FiniteWilsonLoopFitReadout.selectedLoopArea = 25 ∧
          physicalCreutz1980FiniteWilsonLoopFitReadout.comparisonLatticeExtent =
              8 ∧
            ¬PhysicalCreutzFiniteWilsonLoopFitAt
                physicalCreutzGaugeVariantWilsonLoopControl ∧
              ¬PhysicalCreutzFiniteWilsonLoopFitAt
                  physicalCreutzUncontrolledLoopSideControl ∧
                ¬PhysicalCreutzFiniteWilsonLoopFitAt
                    physicalCreutzMissingFiniteSizeComparisonControl ∧
                  ¬PhysicalCreutzFiniteWilsonLoopFitAt
                      physicalCreutzZeroFittedStringTensionControl := by
  refine ⟨physical_creutz_finite_wilson_loop_fit_is_nonvacuous,
    rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalCreutzFiniteWilsonLoopFitAt,
      physicalCreutzGaugeVariantWilsonLoopControl,
      physicalCreutzUncontrolledLoopSideControl,
      physicalCreutzMissingFiniteSizeComparisonControl,
      physicalCreutzZeroFittedStringTensionControl,
      physicalCreutz1980FiniteWilsonLoopFitReadout,
      physicalCreutz1980HeatBathPlaquetteReadout,
      physicalFermiPastaUlam1955QuadraticModalReturnReadout]

theorem creutz_sample_mean_and_error_do_not_equal_the_exact_path_integral :
    PhysicalCreutzFiniteWilsonLoopFitAt
        physicalCreutz1980FiniteWilsonLoopFitReadout ∧
      physicalCreutz1980FiniteWilsonLoopFitReadout.selectedSampleMean =
          1 / 4 ∧
        physicalCreutz1980FiniteWilsonLoopFitReadout.exactPathIntegralValue =
            13 / 50 ∧
          physicalCreutz1980FiniteWilsonLoopFitReadout.selectedSampleMean ≠
              physicalCreutz1980FiniteWilsonLoopFitReadout.exactPathIntegralValue ∧
            PhysicalCreutzFiniteWilsonLoopFitAt
                physicalCreutzExactFiniteSampleControl ∧
              physicalCreutzExactFiniteSampleControl.selectedSampleMean =
                  physicalCreutzExactFiniteSampleControl.exactPathIntegralValue := by
  refine ⟨physical_creutz_finite_wilson_loop_fit_is_nonvacuous,
    rfl, rfl, ?_, ?_, ?_⟩
  · norm_num [physicalCreutz1980FiniteWilsonLoopFitReadout,
      physicalCreutz1980HeatBathPlaquetteReadout,
      physicalFermiPastaUlam1955QuadraticModalReturnReadout]
  · have validated :
        PhysicalValidatedNumericalEvidenceAt
          physicalCreutzExactFiniteSampleControl := by
      refine ⟨selected_semantics_calculation_realizes_nonvacuous_validated_route.2,
        ?_⟩
      norm_num [physicalCreutzExactFiniteSampleControl,
        physicalCreutz1980FiniteWilsonLoopFitReadout,
        physicalCreutz1980HeatBathPlaquetteReadout,
        physicalFermiPastaUlam1955QuadraticModalReturnReadout]
    refine ⟨validated, ?_⟩
    norm_num [PhysicalCreutzFiniteHeatBathEquilibriumAt,
      PhysicalCreutzSU2HeatBathUpdateAt,
      physicalCreutzExactFiniteSampleControl,
      physicalCreutz1980FiniteWilsonLoopFitReadout,
      physicalCreutz1980HeatBathPlaquetteReadout,
      physicalFermiPastaUlam1955QuadraticModalReturnReadout]
  · rfl

theorem creutz_positive_finite_cutoff_string_tension_does_not_prove_continuum_confinement :
    PhysicalCreutzFiniteWilsonLoopFitAt
        physicalCreutz1980FiniteWilsonLoopFitReadout ∧
      physicalCreutz1980FiniteWilsonLoopFitReadout.fittedStringTension =
          1 / 2 ∧
        physicalCreutz1980FiniteWilsonLoopFitReadout.continuumConfinementResidual =
            1 ∧
          physicalCreutz1980FiniteWilsonLoopFitReadout.continuumMassGapResidual =
              1 ∧
            physicalCreutz1980FiniteWilsonLoopFitReadout.continuumExtrapolationPerformed =
                false ∧
              ¬PhysicalCreutzFiniteWilsonLoopFitAt
                  physicalCreutzContinuumConfinementClaimedControl ∧
                ¬PhysicalCreutzFiniteWilsonLoopFitAt
                    physicalCreutzContinuumMassGapClaimedControl ∧
                  ¬PhysicalCreutzFiniteWilsonLoopFitAt
                      physicalCreutzContinuumExtrapolationClaimedControl := by
  refine ⟨physical_creutz_finite_wilson_loop_fit_is_nonvacuous,
    rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
    norm_num [PhysicalCreutzFiniteWilsonLoopFitAt,
      physicalCreutzContinuumConfinementClaimedControl,
      physicalCreutzContinuumMassGapClaimedControl,
      physicalCreutzContinuumExtrapolationClaimedControl,
      physicalCreutz1980FiniteWilsonLoopFitReadout,
      physicalCreutz1980HeatBathPlaquetteReadout,
      physicalFermiPastaUlam1955QuadraticModalReturnReadout]

theorem numerical_energy_checks_do_not_identify_particle_kdv_and_monte_carlo_protocols :
    PhysicalFPUQuadraticModalReturnAt
        physicalFermiPastaUlam1955QuadraticModalReturnReadout ∧
      PhysicalZabuskyKruskalSolitonTrainAt
          physicalZabuskyKruskal1965PeriodicSolitonReadout ∧
        PhysicalCreutzHeatBathPlaquetteAt
            physicalCreutz1980HeatBathPlaquetteReadout ∧
          physicalFermiPastaUlam1955QuadraticModalReturnReadout.method ≠
              physicalZabuskyKruskal1965PeriodicSolitonReadout.method ∧
            physicalZabuskyKruskal1965PeriodicSolitonReadout.method ≠
                physicalCreutz1980HeatBathPlaquetteReadout.method ∧
              physicalFermiPastaUlam1955QuadraticModalReturnReadout.observable ≠
                  physicalCreutz1980HeatBathPlaquetteReadout.observable := by
  refine ⟨physical_fpu_quadratic_chain_numerical_prediction_is_nonvacuous,
    physical_zabusky_kruskal_soliton_run_is_nonvacuous,
    physical_creutz_heat_bath_plaquette_prediction_is_nonvacuous,
    ?_, ?_, ?_⟩ <;>
    decide

theorem source_scoped_numerical_overclaims_remain_epistemically_open :
    physicalNumericalPredictionInterpretationPossibility.TentativeAt
        physicalNumericalPredictionInterpretationEstablishment
          .onePercentModeReturnIsExactFullStateRecurrence
            .fermiPastaUlam1955 ∧
      physicalNumericalPredictionInterpretationPossibility.TentativeAt
          physicalNumericalPredictionInterpretationEstablishment
            .selectedNonequipartitionExcludesLaterThermalization
              .fermiPastaUlam1955 ∧
        physicalNumericalPredictionInterpretationPossibility.TentativeAt
            physicalNumericalPredictionInterpretationEstablishment
              .totalEnergyMonitoringAloneValidatesEveryObservable
                .fermiPastaUlam1955 ∧
          physicalNumericalPredictionInterpretationPossibility.TentativeAt
              physicalNumericalPredictionInterpretationEstablishment
                .discreteParticleChainAutomaticallyEqualsContinuumKdV
                  .fermiPastaUlam1955 ∧
            physicalNumericalPredictionInterpretationPossibility.TentativeAt
                physicalNumericalPredictionInterpretationEstablishment
                  .exactDiscreteMomentumMakesNumericalEnergyExact
                    .zabuskyKruskal1965 ∧
              physicalNumericalPredictionInterpretationPossibility.TentativeAt
                  physicalNumericalPredictionInterpretationEstablishment
                    .computedSolitonCollisionsProveExactMultisolitonIntegrability
                      .zabuskyKruskal1965 ∧
                physicalNumericalPredictionInterpretationPossibility.TentativeAt
                    physicalNumericalPredictionInterpretationEstablishment
                      .finiteProfileRecurrenceExcludesAsymptoticThermalization
                        .zabuskyKruskal1965 ∧
                  physicalNumericalPredictionInterpretationPossibility.TentativeAt
                      physicalNumericalPredictionInterpretationEstablishment
                        .heatBathDetailedBalanceGuaranteesFiniteRunEquilibration
                          .creutz1980 ∧
                    physicalNumericalPredictionInterpretationPossibility.TentativeAt
                        physicalNumericalPredictionInterpretationEstablishment
                          .aSingleOrderedOrRandomStartSufficesForEquilibrium
                            .creutz1980 ∧
                      physicalNumericalPredictionInterpretationPossibility.TentativeAt
                          physicalNumericalPredictionInterpretationEstablishment
                            .finiteMonteCarloSampleEqualsExactPathIntegral
                              .creutz1980 ∧
                        physicalNumericalPredictionInterpretationPossibility.TentativeAt
                            physicalNumericalPredictionInterpretationEstablishment
                              .finiteWilsonLoopAreaFitProvesContinuumConfinement
                                .creutz1980 ∧
                          physicalNumericalPredictionInterpretationPossibility.TentativeAt
                              physicalNumericalPredictionInterpretationEstablishment
                                .finiteCutoffStringTensionProvesContinuumMassGap
                                  .creutz1980 ∧
                            physicalNumericalPredictionInterpretationPossibility.TentativeAt
                                physicalNumericalPredictionInterpretationEstablishment
                                  .finiteLatticeAgreementAutomaticallyTakesTheContinuumLimit
                                    .creutz1980 := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalNumericalPredictionInterpretationPossibility,
    physicalNumericalPredictionInterpretationEstablishment]

theorem
    numerical_prediction_distinguishes_fpu_modal_return_kdv_soliton_recurrence_and_su2_heat_bath :
    PhysicalSourceValidatedNumericalPredictionAt
        .fermiPastaUlam1955
          physicalFermiPastaUlam1955QuadraticModalReturnReadout ∧
      PhysicalSourceValidatedNumericalPredictionAt
          .fermiPastaUlam1955
            physicalFermiPastaUlam1955CubicModeExchangeReadout ∧
        PhysicalSourceValidatedNumericalPredictionAt
            .fermiPastaUlam1955
              physicalFermiPastaUlam1955BrokenLinearModeExchangeReadout ∧
          PhysicalSourceValidatedNumericalPredictionAt
              .zabuskyKruskal1965
                physicalZabuskyKruskal1965PeriodicSolitonReadout ∧
            PhysicalSourceValidatedNumericalPredictionAt
                .zabuskyKruskal1965
                  physicalZabuskyKruskal1965PhaseFocusedRecurrenceReadout ∧
              PhysicalSourceValidatedNumericalPredictionAt
                  .creutz1980
                    physicalCreutz1980HeatBathPlaquetteReadout ∧
                PhysicalSourceValidatedNumericalPredictionAt
                    .creutz1980
                      physicalCreutz1980FiniteWilsonLoopFitReadout ∧
                  physicalFermiPastaUlam1955QuadraticModalReturnReadout.firstModeRelativeTolerance =
                      1 / 100 ∧
                    physicalZabuskyKruskal1965PeriodicSolitonReadout.discreteMomentumDrift =
                        0 ∧
                      physicalZabuskyKruskal1965PeriodicSolitonReadout.numericalEnergyDrift =
                          1 / 100000 ∧
                        physicalZabuskyKruskal1965PeriodicSolitonReadout.comparedPulseCount =
                            7 ∧
                          physicalCreutz1980FiniteWilsonLoopFitReadout.latticeSiteCount =
                              10000 ∧
                            physicalCreutz1980FiniteWilsonLoopFitReadout.selectedLoopSide =
                                5 ∧
                              physicalCreutz1980FiniteWilsonLoopFitReadout.fittedStringTension =
                                1 / 2 := by
  exact
    ⟨⟨rfl, physical_fpu_quadratic_chain_numerical_prediction_is_nonvacuous.1⟩,
      ⟨rfl, physical_fpu_cubic_chain_numerical_prediction_is_nonvacuous.1⟩,
      ⟨rfl, physical_fpu_broken_linear_chain_numerical_prediction_is_nonvacuous.1⟩,
      ⟨rfl, physical_zabusky_kruskal_soliton_run_is_nonvacuous.1⟩,
      ⟨rfl, physical_zabusky_kruskal_near_recurrence_is_nonvacuous.1⟩,
      ⟨rfl, Or.inl physical_creutz_heat_bath_plaquette_prediction_is_nonvacuous⟩,
      ⟨rfl, Or.inr physical_creutz_finite_wilson_loop_fit_is_nonvacuous⟩,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Countermodels

end ValidatedNumericalPredictionContext

end PhysicsLogic.Framework
