import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.QuantumCompletenessDispute
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Remote Prediction from Correlation

Einstein-Podolsky-Rosen 1935, Bohr 1935, and Bell 1964 independently use the
same narrow technical inference before drawing different foundational
conclusions. A prepared bipartite experiment is separated, a procedure on one
subsystem is available for each selected remote quantity, and a paper-local
correlation calculation identifies the remote result with certainty. A
separate physical bridge says that the procedure leaves the remote subsystem
undisturbed.

The framework records the complete shared technical route. Its theory and
world interpretations identify paper-local model use and physical
representation independently of whether the route has been completed; they
do not identify a physical experiment with the act of performing a symbolic
calculation. The neutral route does not define general position, momentum,
spin, wave-function, or hidden-variable theories. Separate source-valued audit
readouts retain EPR's conditional position/momentum values, incompatible
procedures, common-reality premise, and conditional incompleteness, together
with Bohr's actual double-slit preparation, mutually exclusive source-valued
predictions, and contextual rejection of the arrangement-independent
inference, and Bell's singlet anticorrelation, normalized local response,
original three-setting inequality, and explicitly limited no-go conclusion.
None of those source-specific details is promoted into the common inference.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.DescriptiveCompleteness
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.QuantumCompletenessDispute

universe
  uExperiment uSubsystem uQuantity uProcedure uDescription uSituation uRegime
  uTheory uWorld uDerivation

/-- The two operational relations shared before any reality interpretation. -/
structure RemotePredictionObservationContext
    (Quantity : Type uQuantity) (Procedure : Type uProcedure)
    (Regime : Type uRegime) where
  predictableWithCertainty : Procedure -> Quantity -> Regime -> Prop
  leavesUndisturbed : Procedure -> Quantity -> Regime -> Prop

namespace RemotePredictionObservationContext

variable
  {Quantity : Type uQuantity} {Procedure : Type uProcedure}
  {Regime : Type uRegime}

/-- Forget physical admissibility when extracting operational observations. -/
def ofRealityCriterion
    (reality : RealityCriterionContext Quantity Procedure Regime) :
    RemotePredictionObservationContext Quantity Procedure Regime where
  predictableWithCertainty := reality.predictableWithCertainty
  leavesUndisturbed := reality.leavesUndisturbed

/-- An optional philosophical interpretation must preserve both observations. -/
def MatchesRealityCriterion
    (observation : RemotePredictionObservationContext Quantity Procedure Regime)
    (reality : RealityCriterionContext Quantity Procedure Regime) : Prop :=
  observation.predictableWithCertainty = reality.predictableWithCertainty ∧
    observation.leavesUndisturbed = reality.leavesUndisturbed

theorem of_reality_criterion_matches
    (reality : RealityCriterionContext Quantity Procedure Regime) :
    (ofRealityCriterion reality).MatchesRealityCriterion reality :=
  ⟨rfl, rfl⟩

end RemotePredictionObservationContext

/--
Proof-free data identifying the separated-correlation structure used to
explain one selected sector of remote predictions.
-/
structure SeparatedRemoteCorrelationConstraint
    (Experiment : Type uExperiment) (Subsystem : Type uSubsystem)
    (Quantity : Type uQuantity) (Procedure : Type uProcedure)
    (Regime : Type uRegime) where
  experiment : Experiment
  localSubsystem : Subsystem
  remoteSubsystem : Subsystem
  selectedQuantity : Quantity -> Prop
  procedureFor : Quantity -> Procedure
  regime : Regime

/-!
The source-sensitive constraint pairs the common separated-correlation
problem with one independently realized paper-local derivation. It stores no
correlation calculation, prediction, or non-disturbance conclusion.
-/
structure SeparatedRemoteCorrelationDerivationConstraint
    (Experiment : Type uExperiment) (Subsystem : Type uSubsystem)
    (Quantity : Type uQuantity) (Procedure : Type uProcedure)
    (Regime : Type uRegime) (Derivation : Type uDerivation) where
  correlationConstraint :
    SeparatedRemoteCorrelationConstraint
      Experiment Subsystem Quantity Procedure Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The selected phenomenon: an inhabited sector of remote quantities is
predictable with certainty by local procedures that leave those quantities
undisturbed.
-/
structure RemoteCertaintyWithoutDisturbancePhenomenon
    (Experiment : Type uExperiment) (Subsystem : Type uSubsystem)
    (Quantity : Type uQuantity) (Procedure : Type uProcedure)
    (Regime : Type uRegime) where
  experiment : Experiment
  localSubsystem : Subsystem
  remoteSubsystem : Subsystem
  selectedQuantity : Quantity -> Prop
  procedureFor : Quantity -> Procedure
  regime : Regime

/--
Proof-free data and proposition families selected by one exact remote-
correlation route.

No field supplies a proof of preparation, separation, procedure availability,
correlation, prediction, non-disturbance, applicability, theory use, or
physical representation.

The local procedure subsystem and remote predicted subsystem are retained as
separate selected objects. Separation, procedure availability, and the
correlation calculation are indexed by those exact roles.
-/
structure RemoteCorrelationCalculationModel
    (Experiment : Type uExperiment) (Subsystem : Type uSubsystem)
    (Quantity : Type uQuantity)
    (Procedure : Type uProcedure) (Regime : Type uRegime) where
  experiment : Experiment
  localSubsystem : Subsystem
  remoteSubsystem : Subsystem
  regime : Regime
  observation : RemotePredictionObservationContext Quantity Procedure Regime
  selectedQuantity : Quantity → Prop
  procedureFor : Quantity → Procedure
  experimentPreparedAt : Experiment → Regime → Prop
  separatedAfterPreparationAt :
    Experiment → Subsystem → Subsystem → Regime → Prop
  procedureAvailableAt :
    Procedure → Subsystem → Experiment → Regime → Prop
  remoteCorrelationCalculatedAt :
    Procedure → Subsystem → Quantity → Subsystem →
      Experiment → Regime → Prop

/-- A paper-local theory object paired with the selected exact model. -/
structure RemoteCorrelationTheory
    (Theory : Type uTheory)
    (Experiment : Type uExperiment) (Subsystem : Type uSubsystem)
    (Quantity : Type uQuantity)
    (Procedure : Type uProcedure) (Regime : Type uRegime) where
  theory : Theory
  model :
    RemoteCorrelationCalculationModel
      Experiment Subsystem Quantity Procedure Regime

/-- A represented separated-system experiment paired with the exact model. -/
structure RemoteCorrelationWorld
    (World : Type uWorld)
    (Experiment : Type uExperiment) (Subsystem : Type uSubsystem)
    (Quantity : Type uQuantity)
    (Procedure : Type uProcedure) (Regime : Type uRegime) where
  world : World
  model :
    RemoteCorrelationCalculationModel
      Experiment Subsystem Quantity Procedure Regime

/-- Every proposition retained by the exact shared EPR/Bell route. -/
inductive RemoteCorrelationPredictionClaim
    (Quantity : Type uQuantity) where
  | selectedRemoteCorrelationSemantics
  | selectedSeparatedCorrelationSetup
  | selectedInhabitedRemoteCorrelationSetup
  | distinctSubsystems
  | correlationCalculation
  | predictionReadoutBridge
  | nonDisturbanceBridge
  | remoteCorrelationRouteApplicable
  | certainPrediction (quantity : Quantity)
  | remoteNonDisturbance (quantity : Quantity)
  | nonvacuousRemoteCorrelationPrediction
  | establishedRemoteCorrelationPrediction

/--
Paper-local theory and world meanings for an exact selected model. A model
consequence transfers only through explicit theory and representation bridges.
-/
structure RemoteCorrelationPredictionInterpretation
    (Theory : Type uTheory) (World : Type uWorld)
    (Experiment : Type uExperiment) (Subsystem : Type uSubsystem)
    (Quantity : Type uQuantity)
    (Procedure : Type uProcedure) (Regime : Type uRegime) where
  theoryUsesRemoteCorrelationModel :
    Theory →
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime → Prop
  remoteCorrelationModelRepresentsWorld :
    RemoteCorrelationCalculationModel
      Experiment Subsystem Quantity Procedure Regime → World → Prop
  theoryClaim :
    Theory →
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime →
          RemoteCorrelationPredictionClaim Quantity → Prop
  physicalClaim :
    World →
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime →
          RemoteCorrelationPredictionClaim Quantity → Prop

def remoteCorrelationTheoryAt
    {Theory : Type uTheory}
    {Experiment : Type uExperiment} {Subsystem : Type uSubsystem}
    {Quantity : Type uQuantity}
    {Procedure : Type uProcedure} {Regime : Type uRegime}
    (theory : Theory)
    (model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime) :
    RemoteCorrelationTheory
      Theory Experiment Subsystem Quantity Procedure Regime :=
  ⟨theory, model⟩

def remoteCorrelationWorldAt
    {World : Type uWorld}
    {Experiment : Type uExperiment} {Subsystem : Type uSubsystem}
    {Quantity : Type uQuantity}
    {Procedure : Type uProcedure} {Regime : Type uRegime}
    (world : World)
    (model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime) :
    RemoteCorrelationWorld
      World Experiment Subsystem Quantity Procedure Regime :=
  ⟨world, model⟩

structure RemoteCorrelationPredictionContext
    (Experiment : Type uExperiment) (Subsystem : Type uSubsystem)
    (Quantity : Type uQuantity)
    (Procedure : Type uProcedure) (Regime : Type uRegime) where
  observation : RemotePredictionObservationContext Quantity Procedure Regime

  selectedExperiment : Experiment
  selectedLocalSubsystem : Subsystem
  selectedRemoteSubsystem : Subsystem
  selectedRegime : Regime
  selectedQuantity : Quantity → Prop
  procedureFor : Quantity → Procedure

  experimentPreparedAt : Experiment → Regime → Prop
  separatedAfterPreparationAt :
    Experiment → Subsystem → Subsystem → Regime → Prop
  procedureAvailableAt :
    Procedure → Subsystem → Experiment → Regime → Prop
  remoteCorrelationCalculatedAt :
    Procedure → Subsystem → Quantity → Subsystem →
      Experiment → Regime → Prop

namespace RemoteCorrelationCalculationModel

variable
  {Experiment : Type uExperiment} {Subsystem : Type uSubsystem}
  {Quantity : Type uQuantity}
  {Procedure : Type uProcedure} {Regime : Type uRegime}
  (model :
    RemoteCorrelationCalculationModel
      Experiment Subsystem Quantity Procedure Regime)

def Setup : Prop :=
  model.experimentPreparedAt model.experiment model.regime ∧
    model.localSubsystem ≠ model.remoteSubsystem ∧
      model.separatedAfterPreparationAt model.experiment
          model.localSubsystem model.remoteSubsystem model.regime ∧
        ∀ quantity,
          model.selectedQuantity quantity →
            model.procedureAvailableAt
              (model.procedureFor quantity) model.localSubsystem
                model.experiment model.regime

def CorrelationCalculation : Prop :=
  ∀ quantity,
    model.selectedQuantity quantity →
      model.remoteCorrelationCalculatedAt
        (model.procedureFor quantity) model.localSubsystem quantity
          model.remoteSubsystem model.experiment model.regime

def PredictionReadoutBridge : Prop :=
  model.Setup →
    model.CorrelationCalculation →
      ∀ quantity,
        model.selectedQuantity quantity →
          model.observation.predictableWithCertainty
            (model.procedureFor quantity) quantity model.regime

def NonDisturbanceBridge : Prop :=
  model.Setup →
    ∀ quantity,
      model.selectedQuantity quantity →
        model.observation.leavesUndisturbed
          (model.procedureFor quantity) quantity model.regime

/-- At least one physical quantity is selected for remote prediction. -/
def HasSelectedQuantity : Prop :=
  ∃ quantity, model.selectedQuantity quantity

def TechnicalRouteApplicable : Prop :=
  model.Setup ∧
    model.CorrelationCalculation ∧
      model.PredictionReadoutBridge ∧
        model.NonDisturbanceBridge ∧
          model.HasSelectedQuantity

def RemoteCorrelationPrediction : Prop :=
  ∀ quantity,
    model.selectedQuantity quantity →
      model.observation.predictableWithCertainty
          (model.procedureFor quantity) quantity model.regime ∧
        model.observation.leavesUndisturbed
          (model.procedureFor quantity) quantity model.regime

/--
The complete realized remote-correlation result at one proof-free model.

This direct proposition is stronger than the implication-valued route:
preparation, subsystem separation, procedure availability, the correlation
calculation, both physical bridges, and the prediction conclusion all hold at
the model's own data, and at least one selected remote quantity witnesses that
the universal route is not empty.

Physical admissibility is intentionally absent. EPR, Bohr, and Bell share
certainty and non-disturbance before EPR applies a further reality criterion,
Bohr rejects the arrangement-independent inference, and Bell applies a
predetermination principle.
-/
def NonvacuousRemoteCorrelationPredictionAt : Prop :=
  model.Setup ∧
    model.CorrelationCalculation ∧
      model.PredictionReadoutBridge ∧
        model.NonDisturbanceBridge ∧
          model.HasSelectedQuantity ∧
            model.RemoteCorrelationPrediction

/-- The exact separated-correlation constraint selected by this model. -/
def selectedSeparatedRemoteCorrelationConstraint :
    SeparatedRemoteCorrelationConstraint
      Experiment Subsystem Quantity Procedure Regime where
  experiment := model.experiment
  localSubsystem := model.localSubsystem
  remoteSubsystem := model.remoteSubsystem
  selectedQuantity := model.selectedQuantity
  procedureFor := model.procedureFor
  regime := model.regime

/-- The selected separated-correlation constraint with one source route. -/
def selectedSeparatedRemoteCorrelationDerivationConstraint
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    SeparatedRemoteCorrelationDerivationConstraint
      Experiment Subsystem Quantity Procedure Regime Derivation where
  correlationConstraint := model.selectedSeparatedRemoteCorrelationConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact nonempty certainty-without-disturbance phenomenon selected here. -/
def selectedRemoteCertaintyWithoutDisturbancePhenomenon :
    RemoteCertaintyWithoutDisturbancePhenomenon
      Experiment Subsystem Quantity Procedure Regime where
  experiment := model.experiment
  localSubsystem := model.localSubsystem
  remoteSubsystem := model.remoteSubsystem
  selectedQuantity := model.selectedQuantity
  procedureFor := model.procedureFor
  regime := model.regime

/--
Structural-explanation semantics for remote certainty without disturbance.
The constraint is satisfied only by the exact model with its prepared and
separated setup, calculated correlations, both physical bridges, and a
nonempty selected quantity sector. The explained phenomenon contains neither
physical admissibility nor any completeness or predetermination conclusion.
-/
def toStructuralExplanationContext :
    StructuralExplanationContext
      (RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime)
      (SeparatedRemoteCorrelationConstraint
        Experiment Subsystem Quantity Procedure Regime)
      (RemoteCertaintyWithoutDisturbancePhenomenon
        Experiment Subsystem Quantity Procedure Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedSeparatedRemoteCorrelationConstraint ∧
        regime = model.regime ∧
          candidate.Setup ∧
            candidate.CorrelationCalculation ∧
              candidate.PredictionReadoutBridge ∧
                candidate.NonDisturbanceBridge ∧
                  candidate.HasSelectedQuantity
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon =
          model.selectedRemoteCertaintyWithoutDisturbancePhenomenon ∧
        regime = model.regime ∧
          candidate.HasSelectedQuantity ∧
            candidate.RemoteCorrelationPrediction

/--
The realized separated-correlation structure explains the selected inhabited
sector of certain, non-disturbing remote predictions.
-/
def DirectStructuralRemoteCorrelationPredictionExplanationAt : Prop :=
  model.toStructuralExplanationContext.StructurallyExplains
    model model.selectedRemoteCertaintyWithoutDisturbancePhenomenon
      model.regime

/-!
Source-sensitive structural semantics retain the same exact separated model
and certainty-without-disturbance phenomenon while independently requiring a
typed paper-local derivation and the complete technical route.
-/
def toSourceSensitiveStructuralExplanationContext
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime)
      (SeparatedRemoteCorrelationDerivationConstraint
        Experiment Subsystem Quantity Procedure Regime Derivation)
      (RemoteCertaintyWithoutDisturbancePhenomenon
        Experiment Subsystem Quantity Procedure Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedSeparatedRemoteCorrelationDerivationConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            candidate.Setup ∧
              candidate.CorrelationCalculation ∧
                candidate.PredictionReadoutBridge ∧
                  candidate.NonDisturbanceBridge ∧
                    candidate.HasSelectedQuantity
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon =
          model.selectedRemoteCertaintyWithoutDisturbancePhenomenon ∧
        regime = model.regime ∧
          candidate.HasSelectedQuantity ∧
            candidate.RemoteCorrelationPrediction

/-- Source-sensitive explanation of remote certainty without disturbance. -/
def DirectSourceStructuralRemoteCorrelationPredictionExplanationAt
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (model.toSourceSensitiveStructuralExplanationContext
      sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedRemoteCertaintyWithoutDisturbancePhenomenon
      model.regime

theorem separated_correlation_route_structurally_explains_remote_prediction
    (setup : model.Setup)
    (calculation : model.CorrelationCalculation)
    (predictionBridge : model.PredictionReadoutBridge)
    (nonDisturbanceBridge : model.NonDisturbanceBridge)
    (selectedQuantity : model.HasSelectedQuantity) :
    model.DirectStructuralRemoteCorrelationPredictionExplanationAt := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    model.toStructuralExplanationContext model
      model.selectedSeparatedRemoteCorrelationConstraint
      model.selectedRemoteCertaintyWithoutDisturbancePhenomenon model.regime
  · exact
      ⟨rfl, rfl, rfl, setup, calculation, predictionBridge,
        nonDisturbanceBridge, selectedQuantity⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _regime, candidateSetup, candidateCalculation,
        candidatePredictionBridge, candidateNonDisturbanceBridge,
        candidateSelectedQuantity⟩
    have prediction : candidate.RemoteCorrelationPrediction := by
      intro quantity selected
      exact
        ⟨candidatePredictionBridge candidateSetup candidateCalculation
            quantity selected,
          candidateNonDisturbanceBridge candidateSetup quantity selected⟩
    exact
      ⟨rfl, rfl, rfl, candidateSelectedQuantity, prediction⟩

/-!
A realized source derivation and complete separated-correlation route explain
the selected remote prediction without consuming an established endpoint or
the ordinary explanation.
-/
theorem
    source_derivation_and_separated_correlation_route_structurally_explain_remote_prediction
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (setup : model.Setup)
    (calculation : model.CorrelationCalculation)
    (predictionBridge : model.PredictionReadoutBridge)
    (nonDisturbanceBridge : model.NonDisturbanceBridge)
    (selectedQuantity : model.HasSelectedQuantity) :
    model.DirectSourceStructuralRemoteCorrelationPredictionExplanationAt
      sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (model.toSourceSensitiveStructuralExplanationContext
      sourceDerivation derivationObtains)
    model
      (model.selectedSeparatedRemoteCorrelationDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedRemoteCertaintyWithoutDisturbancePhenomenon model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized, setup, calculation, predictionBridge,
        nonDisturbanceBridge, selectedQuantity⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _regime, _source, candidateSetup,
        candidateCalculation, candidatePredictionBridge,
        candidateNonDisturbanceBridge, candidateSelectedQuantity⟩
    have prediction : candidate.RemoteCorrelationPrediction := by
      intro quantity selected
      exact
        ⟨candidatePredictionBridge candidateSetup candidateCalculation
            quantity selected,
          candidateNonDisturbanceBridge candidateSetup quantity selected⟩
    exact ⟨rfl, rfl, rfl, candidateSelectedQuantity, prediction⟩

/-- A source-sensitive remote explanation exposes its derivation. -/
theorem source_structural_remote_correlation_explanation_exposes_derivation
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      model.DirectSourceStructuralRemoteCorrelationPredictionExplanationAt
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/-- Source-sensitive remote explanation entails the ordinary explanation. -/
theorem
    source_structural_remote_correlation_explanation_entails_ordinary_explanation
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      model.DirectSourceStructuralRemoteCorrelationPredictionExplanationAt
        sourceDerivation derivationObtains) :
    model.DirectStructuralRemoteCorrelationPredictionExplanationAt := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact
    model.separated_correlation_route_structurally_explains_remote_prediction
      satisfied.2.2.2.2.1 satisfied.2.2.2.2.2.1
        satisfied.2.2.2.2.2.2.1 satisfied.2.2.2.2.2.2.2.1
          satisfied.2.2.2.2.2.2.2.2

/-- Structural explanation entails the exact inhabited prediction phenomenon. -/
theorem structural_remote_correlation_explanation_exposes_prediction
    (explanation :
      model.DirectStructuralRemoteCorrelationPredictionExplanationAt) :
    model.HasSelectedQuantity ∧ model.RemoteCorrelationPrediction := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      model.toStructuralExplanationContext model
        model.selectedRemoteCertaintyWithoutDisturbancePhenomenon
          model.regime explanation
  exact obtains.2.2.2

end RemoteCorrelationCalculationModel

namespace RemoteCorrelationPredictionContext

variable
  {Experiment : Type uExperiment} {Subsystem : Type uSubsystem}
  {Quantity : Type uQuantity}
  {Procedure : Type uProcedure} {Regime : Type uRegime}
  (context :
    RemoteCorrelationPredictionContext
      Experiment Subsystem Quantity Procedure Regime)

/-- The exact proof-free model induced by this context at selected indices. -/
def modelAt
    (experiment : Experiment)
    (localSubsystem remoteSubsystem : Subsystem)
    (regime : Regime) :
    RemoteCorrelationCalculationModel
      Experiment Subsystem Quantity Procedure Regime :=
  {
    experiment := experiment
    localSubsystem := localSubsystem
    remoteSubsystem := remoteSubsystem
    regime := regime
    observation := context.observation
    selectedQuantity := context.selectedQuantity
    procedureFor := context.procedureFor
    experimentPreparedAt := context.experimentPreparedAt
    separatedAfterPreparationAt := context.separatedAfterPreparationAt
    procedureAvailableAt := context.procedureAvailableAt
    remoteCorrelationCalculatedAt :=
      context.remoteCorrelationCalculatedAt
  }

def selectedModel :
    RemoteCorrelationCalculationModel
      Experiment Subsystem Quantity Procedure Regime :=
  context.modelAt context.selectedExperiment
    context.selectedLocalSubsystem context.selectedRemoteSubsystem
      context.selectedRegime

/--
Exact selected semantics retains the experiment, both subsystem roles, regime,
both operational observation relations, quantity selection, procedure
assignment, and all four route-used physical relation families. Philosophical
physical admissibility is not part of the selected technical model.
-/
def SelectedRemoteCorrelationSemanticsAt
    (model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime) : Prop :=
  model = context.selectedModel

/--
The exact selected prepared and separated experiment, together with a witness
that at least one remote quantity is selected, before any correlation
calculation or prediction bridge is used.
-/
def SelectedRemoteCorrelationSetupAt
    (model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime) : Prop :=
  context.SelectedRemoteCorrelationSemanticsAt model ∧
    model.Setup ∧
      model.HasSelectedQuantity

def SetupAt
    (_context :
      RemoteCorrelationPredictionContext
        Experiment Subsystem Quantity Procedure Regime)
    (model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime) : Prop :=
  model.Setup

def CorrelationCalculationAt
    (_context :
      RemoteCorrelationPredictionContext
        Experiment Subsystem Quantity Procedure Regime)
    (model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime) : Prop :=
  model.CorrelationCalculation

def PredictionReadoutBridgeAt
    (_context :
      RemoteCorrelationPredictionContext
        Experiment Subsystem Quantity Procedure Regime)
    (model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime) : Prop :=
  model.PredictionReadoutBridge

def NonDisturbanceBridgeAt
    (_context :
      RemoteCorrelationPredictionContext
        Experiment Subsystem Quantity Procedure Regime)
    (model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime) : Prop :=
  model.NonDisturbanceBridge

def RemoteCorrelationRouteApplicableAt
    (model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime) : Prop :=
  context.SelectedRemoteCorrelationSemanticsAt model ∧
    model.TechnicalRouteApplicable

/--
The output-led established result: exact selected semantics together with the
direct, inhabited remote-correlation prediction at the model's own data.
-/
def EstablishedRemoteCorrelationPredictionAt
    (model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime) : Prop :=
  context.SelectedRemoteCorrelationSemanticsAt model ∧
    model.NonvacuousRemoteCorrelationPredictionAt

theorem established_prediction_iff_selected_nonvacuous
    (model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime) :
    context.EstablishedRemoteCorrelationPredictionAt model ↔
      context.SelectedRemoteCorrelationSemanticsAt model ∧
        model.NonvacuousRemoteCorrelationPredictionAt :=
  Iff.rfl

/-- The exact technical meaning of every shared claim at one model. -/
def ClaimHoldsAt
    (model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime)
    (claim : RemoteCorrelationPredictionClaim Quantity) : Prop :=
  match claim with
  | .selectedRemoteCorrelationSemantics =>
      context.SelectedRemoteCorrelationSemanticsAt model
  | .selectedSeparatedCorrelationSetup => context.SetupAt model
  | .selectedInhabitedRemoteCorrelationSetup =>
      context.SelectedRemoteCorrelationSetupAt model
  | .distinctSubsystems =>
      model.localSubsystem ≠ model.remoteSubsystem
  | .correlationCalculation => context.CorrelationCalculationAt model
  | .predictionReadoutBridge => context.PredictionReadoutBridgeAt model
  | .nonDisturbanceBridge => context.NonDisturbanceBridgeAt model
  | .remoteCorrelationRouteApplicable =>
      context.RemoteCorrelationRouteApplicableAt model
  | .certainPrediction quantity =>
      model.selectedQuantity quantity →
        model.observation.predictableWithCertainty
          (model.procedureFor quantity) quantity model.regime
  | .remoteNonDisturbance quantity =>
      model.selectedQuantity quantity →
        model.observation.leavesUndisturbed
          (model.procedureFor quantity) quantity model.regime
  | .nonvacuousRemoteCorrelationPrediction =>
      model.NonvacuousRemoteCorrelationPredictionAt
  | .establishedRemoteCorrelationPrediction =>
      context.EstablishedRemoteCorrelationPredictionAt model

/- Compatibility names for the context's exact selected model. -/
def Setup : Prop :=
  context.SetupAt context.selectedModel

def CorrelationCalculation : Prop :=
  context.CorrelationCalculationAt context.selectedModel

def PredictionReadoutBridge : Prop :=
  context.PredictionReadoutBridgeAt context.selectedModel

def NonDisturbanceBridge : Prop :=
  context.NonDisturbanceBridgeAt context.selectedModel

def RouteApplicable : Prop :=
  context.RemoteCorrelationRouteApplicableAt context.selectedModel

def EstablishedRemoteCorrelationPrediction : Prop :=
  context.EstablishedRemoteCorrelationPredictionAt context.selectedModel

def ClaimHolds
    (claim : RemoteCorrelationPredictionClaim Quantity) : Prop :=
  context.ClaimHoldsAt context.selectedModel claim

/--
Interpret an exact correlation model without identifying it with the theory
using it or the represented separated-system experiment.
-/
def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      RemoteCorrelationPredictionInterpretation
        Theory World Experiment Subsystem Quantity Procedure Regime) :
    TheoryModelContext
      (RemoteCorrelationWorld
        World Experiment Subsystem Quantity Procedure Regime)
      (RemoteCorrelationTheory
        Theory Experiment Subsystem Quantity Procedure Regime)
      (RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime)
      (RemoteCorrelationPredictionClaim Quantity)
      Unit where
  modelOf model theory :=
    theory.model = model ∧
      context.SelectedRemoteCorrelationSetupAt model ∧
        interpretation.theoryUsesRemoteCorrelationModel
          theory.theory model
  represents model world _scope :=
    world.model = model ∧
      context.SelectedRemoteCorrelationSetupAt model ∧
        interpretation.remoteCorrelationModelRepresentsWorld
          model world.world
  modelEntails model claim _scope :=
    context.SelectedRemoteCorrelationSemanticsAt model ∧
      context.ClaimHoldsAt model claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesRemoteCorrelationModel
        theory.theory theory.model ∧
      interpretation.theoryClaim theory.theory theory.model claim
  trueIn world claim _scope :=
    interpretation.remoteCorrelationModelRepresentsWorld
        world.model world.world ∧
      interpretation.physicalClaim world.world world.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      RemoteCorrelationPredictionInterpretation
        Theory World Experiment Subsystem Quantity Procedure Regime)
    (theory : Theory)
    (world : World)
    (model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime) : Prop :=
  let semantics := context.toTheoryModelContext interpretation
  semantics.ModelConclusionsTransferToTheory
      model (remoteCorrelationTheoryAt theory model) () ∧
    semantics.ModelConclusionsAreWorldSound
      model (remoteCorrelationWorldAt world model) ()

def TheoryModelGroundedRemoteCorrelationPredictionAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      RemoteCorrelationPredictionInterpretation
        Theory World Experiment Subsystem Quantity Procedure Regime)
    (theory : Theory)
    (world : World)
    (model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime) : Prop :=
  context.EstablishedRemoteCorrelationPredictionAt model ∧
    context.TheoryModelGroundingAt
      interpretation theory world model

def TheoryModelGrounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      RemoteCorrelationPredictionInterpretation
        Theory World Experiment Subsystem Quantity Procedure Regime)
    (theory : Theory)
    (world : World) : Prop :=
  context.TheoryModelGroundingAt
    interpretation theory world context.selectedModel

def TheoryModelGroundedRemoteCorrelationPrediction
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      RemoteCorrelationPredictionInterpretation
        Theory World Experiment Subsystem Quantity Procedure Regime)
    (theory : Theory)
    (world : World) : Prop :=
  context.TheoryModelGroundedRemoteCorrelationPredictionAt
    interpretation theory world context.selectedModel

theorem setup_calculation_and_bridges_make_route_applicable
    {model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime}
    (selectedSetup : context.SelectedRemoteCorrelationSetupAt model)
    (calculation : context.CorrelationCalculationAt model)
    (predictionBridge : context.PredictionReadoutBridgeAt model)
    (nonDisturbanceBridge : context.NonDisturbanceBridgeAt model) :
    context.RemoteCorrelationRouteApplicableAt model :=
  ⟨selectedSetup.1, selectedSetup.2.1, calculation, predictionBridge,
    nonDisturbanceBridge, selectedSetup.2.2⟩

theorem applicable_route_establishes_remote_correlation_prediction
    {model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime}
    (applicable : context.RemoteCorrelationRouteApplicableAt model) :
    context.EstablishedRemoteCorrelationPredictionAt model := by
  rcases applicable.2 with
    ⟨setup, calculation, predictionBridge, nonDisturbanceBridge,
      selectedQuantity⟩
  have prediction : model.RemoteCorrelationPrediction := by
    intro quantity selected
    exact
      ⟨predictionBridge setup calculation quantity selected,
        nonDisturbanceBridge setup quantity selected⟩
  exact
    ⟨applicable.1,
      ⟨setup, calculation, predictionBridge, nonDisturbanceBridge,
        selectedQuantity, prediction⟩⟩

/-- The applicable technical route also realizes its structural explanation. -/
theorem applicable_route_realizes_structural_remote_correlation_explanation
    {model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime}
    (applicable : context.RemoteCorrelationRouteApplicableAt model) :
    model.DirectStructuralRemoteCorrelationPredictionExplanationAt :=
  model.separated_correlation_route_structurally_explains_remote_prediction
    applicable.2.1
    applicable.2.2.1
    applicable.2.2.2.1
    applicable.2.2.2.2.1
    applicable.2.2.2.2.2

/-- A realized source derivation plus the exact applicable route explains it. -/
theorem
    source_derivation_and_applicable_route_realize_source_structural_remote_correlation_explanation
    {model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.RemoteCorrelationRouteApplicableAt model) :
    model.DirectSourceStructuralRemoteCorrelationPredictionExplanationAt
      sourceDerivation derivationObtains :=
  model
    |>.source_derivation_and_separated_correlation_route_structurally_explain_remote_prediction
      sourceDerivation derivationObtains sourceRealized
        applicable.2.1 applicable.2.2.1 applicable.2.2.2.1
          applicable.2.2.2.2.1 applicable.2.2.2.2.2

/--
The output-led established result directly exhibits the inhabited physical
remote-correlation prediction; no second selected-quantity premise is needed.
-/
theorem
    established_prediction_exhibits_nonvacuous_remote_correlation_prediction
    {model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime}
    (established :
      context.EstablishedRemoteCorrelationPredictionAt model) :
    model.NonvacuousRemoteCorrelationPredictionAt :=
  established.2

theorem established_prediction_exposes_complete_technical_route
    {model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime}
    (established :
      context.EstablishedRemoteCorrelationPredictionAt model) :
    context.RemoteCorrelationRouteApplicableAt model :=
  ⟨established.1, established.2.1, established.2.2.1,
    established.2.2.2.1, established.2.2.2.2.1,
    established.2.2.2.2.2.1⟩

theorem established_prediction_exposes_selected_semantics
    {model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime}
    (established :
      context.EstablishedRemoteCorrelationPredictionAt model) :
    context.SelectedRemoteCorrelationSemanticsAt model :=
  established.1

theorem established_prediction_realizes_every_shared_claim
    {model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime}
    (established :
      context.EstablishedRemoteCorrelationPredictionAt model) :
    ∀ claim, context.ClaimHoldsAt model claim := by
  intro claim
  cases claim with
  | selectedRemoteCorrelationSemantics => exact established.1
  | selectedSeparatedCorrelationSetup => exact established.2.1
  | selectedInhabitedRemoteCorrelationSetup =>
      exact ⟨established.1, established.2.1,
        established.2.2.2.2.2.1⟩
  | distinctSubsystems => exact established.2.1.2.1
  | correlationCalculation => exact established.2.2.1
  | predictionReadoutBridge => exact established.2.2.2.1
  | nonDisturbanceBridge => exact established.2.2.2.2.1
  | remoteCorrelationRouteApplicable =>
      exact context.established_prediction_exposes_complete_technical_route
        established
  | certainPrediction quantity =>
      intro selected
      exact (established.2.2.2.2.2.2 quantity selected).1
  | remoteNonDisturbance quantity =>
      intro selected
      exact (established.2.2.2.2.2.2 quantity selected).2
  | nonvacuousRemoteCorrelationPrediction => exact established.2
  | establishedRemoteCorrelationPrediction => exact established

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      RemoteCorrelationPredictionInterpretation
        Theory World Experiment Subsystem Quantity Procedure Regime)
    (theory : Theory)
    (world : World)
    (model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime)
    (selectedSetup : context.SelectedRemoteCorrelationSetupAt model)
    (theoryUses :
      interpretation.theoryUsesRemoteCorrelationModel theory model)
    (represents :
      interpretation.remoteCorrelationModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.theoryClaim theory model claim)
    (physicalTransfer :
      ∀ claim,
        context.ClaimHoldsAt model claim →
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUses⟩
    · intro claim modelConclusion
      exact ⟨theoryUses, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, represents⟩
    · intro claim modelConclusion
      exact ⟨represents, physicalTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_remote_correlation_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      RemoteCorrelationPredictionInterpretation
        Theory World Experiment Subsystem Quantity Procedure Regime}
    {theory : Theory}
    {world : World}
    {model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime}
    (grounding :
      context.TheoryModelGroundingAt interpretation theory world model) :
    context.SelectedRemoteCorrelationSetupAt model :=
  grounding.1.1.2.1

theorem established_prediction_and_grounding_establish_theory_model_grounded_prediction
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      RemoteCorrelationPredictionInterpretation
        Theory World Experiment Subsystem Quantity Procedure Regime)
    {theory : Theory}
    {world : World}
    {model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime}
    (established :
      context.EstablishedRemoteCorrelationPredictionAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedRemoteCorrelationPredictionAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_prediction_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      RemoteCorrelationPredictionInterpretation
        Theory World Experiment Subsystem Quantity Procedure Regime}
    {theory : Theory}
    {world : World}
    {model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime}
    (grounded :
      context.TheoryModelGroundedRemoteCorrelationPredictionAt
        interpretation theory world model) :
    context.RemoteCorrelationRouteApplicableAt model :=
  context.established_prediction_exposes_complete_technical_route grounded.1

theorem grounded_prediction_exposes_distinct_subsystems
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      RemoteCorrelationPredictionInterpretation
        Theory World Experiment Subsystem Quantity Procedure Regime}
    {theory : Theory}
    {world : World}
    {model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime}
    (grounded :
      context.TheoryModelGroundedRemoteCorrelationPredictionAt
        interpretation theory world model) :
    model.localSubsystem ≠ model.remoteSubsystem :=
  grounded.1.2.1.2.1

theorem grounded_prediction_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      RemoteCorrelationPredictionInterpretation
        Theory World Experiment Subsystem Quantity Procedure Regime}
    {theory : Theory}
    {world : World}
    {model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime}
    (grounded :
      context.TheoryModelGroundedRemoteCorrelationPredictionAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_prediction_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      RemoteCorrelationPredictionInterpretation
        Theory World Experiment Subsystem Quantity Procedure Regime}
    {theory : Theory}
    {world : World}
    {model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime}
    (grounded :
      context.TheoryModelGroundedRemoteCorrelationPredictionAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (remoteCorrelationTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (remoteCorrelationWorldAt world model) claim () := by
  intro claim
  have modelClaim :=
    context.established_prediction_realizes_every_shared_claim
      grounded.1 claim
  have modelConclusion :
      (context.toTheoryModelContext interpretation).modelEntails
        model claim () :=
    ⟨grounded.1.1, modelClaim⟩
  exact
    ⟨grounded.2.1.2 claim modelConclusion,
      grounded.2.2.2 claim modelConclusion⟩

theorem established_route_exposes_complete_setup
    {model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime}
    (established :
      context.EstablishedRemoteCorrelationPredictionAt model) :
    context.SetupAt model :=
  established.2.1

theorem established_route_exposes_distinct_subsystems
    {model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime}
    (established :
      context.EstablishedRemoteCorrelationPredictionAt model) :
    model.localSubsystem ≠ model.remoteSubsystem :=
  established.2.1.2.1

theorem established_route_exposes_calculation_and_bridges
    {model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime}
    (established :
      context.EstablishedRemoteCorrelationPredictionAt model) :
    context.CorrelationCalculationAt model ∧
      context.PredictionReadoutBridgeAt model ∧
        context.NonDisturbanceBridgeAt model :=
  ⟨established.2.2.1, established.2.2.2.1,
    established.2.2.2.2.1⟩

theorem established_route_exposes_selected_prediction
    {model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime}
    (established :
      context.EstablishedRemoteCorrelationPredictionAt model)
    {quantity : Quantity}
    (selected : model.selectedQuantity quantity) :
    model.observation.predictableWithCertainty
        (model.procedureFor quantity) quantity model.regime ∧
      model.observation.leavesUndisturbed
        (model.procedureFor quantity) quantity model.regime :=
  established.2.2.2.2.2.2 quantity selected

theorem established_route_exposes_complete_route
    {model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime}
    (established :
      context.EstablishedRemoteCorrelationPredictionAt model) :
    context.RemoteCorrelationRouteApplicableAt model :=
  context.established_prediction_exposes_complete_technical_route established

theorem established_route_and_arrangement_independent_reality_criterion_make_quantity_admissible
    {model :
      RemoteCorrelationCalculationModel
        Experiment Subsystem Quantity Procedure Regime}
    (established :
      context.EstablishedRemoteCorrelationPredictionAt model)
    (reality : RealityCriterionContext Quantity Procedure Regime)
    (interpretation : model.observation.MatchesRealityCriterion reality)
    (criterion : reality.SufficientRealityCriterion)
    {quantity : Quantity}
    (selected : model.selectedQuantity quantity) :
    reality.physicallyAdmissible quantity model.regime := by
  have prediction :=
    context.established_route_exposes_selected_prediction
      established selected
  exact
    criterion (model.procedureFor quantity) quantity
      model.regime
      (interpretation.1 ▸ prediction.1)
      (interpretation.2 ▸ prediction.2)

def SelectedPredictionsTransferToAlternativeRealityAt
    {Situation : Type uSituation}
    (alternativeReality :
      AlternativeProcedureRealityContext
        Quantity Procedure Situation Regime)
    (situation : Situation) : Prop :=
  ∀ quantity,
    context.selectedQuantity quantity →
      (context.observation.predictableWithCertainty
          (context.procedureFor quantity) quantity context.selectedRegime →
        alternativeReality.predictableWithCertainty
          (context.procedureFor quantity) quantity situation
            context.selectedRegime) ∧
      (context.observation.leavesUndisturbed
          (context.procedureFor quantity) quantity context.selectedRegime →
        alternativeReality.leavesSituationUndisturbed
          (context.procedureFor quantity) quantity situation
            context.selectedRegime)

theorem two_selected_predictions_common_reality_and_joint_obstruction_exclude_completeness
    {Description : Type uDescription} {Situation : Type uSituation}
    (established : context.EstablishedRemoteCorrelationPrediction)
    (alternativeReality :
      AlternativeProcedureRealityContext
        Quantity Procedure Situation Regime)
    (situation : Situation)
    (predictionTransfer :
      context.SelectedPredictionsTransferToAlternativeRealityAt
        alternativeReality situation)
    (first second : Quantity)
    (criterion :
      alternativeReality.SufficientProcedureRelativeRealityCriterion)
    (commonReality :
      alternativeReality.CommonRealityAcrossAt
        (context.procedureFor first) (context.procedureFor second)
          situation context.selectedRegime)
    (completeness :
      CompletenessContext Description Quantity Regime)
    (description : Description)
    (sameAdmissibility :
      alternativeReality.MatchesCompletenessContextAt
        completeness situation context.selectedRegime)
    (firstSelected : context.selectedQuantity first)
    (secondSelected : context.selectedQuantity second)
    (jointRepresentationExcluded :
      ¬(completeness.representedBy
          description first context.selectedRegime ∧
        completeness.representedBy
          description second context.selectedRegime)) :
    ¬completeness.CompleteAt
      description context.selectedRegime := by
  have firstPrediction :=
    context.established_route_exposes_selected_prediction
      established firstSelected
  have secondPrediction :=
    context.established_route_exposes_selected_prediction
      established secondSelected
  have firstTransfer := predictionTransfer first firstSelected
  have secondTransfer := predictionTransfer second secondSelected
  exact
    procedure_relative_reality_and_common_reality_exclude_completeness
      alternativeReality completeness description
      (context.procedureFor first) (context.procedureFor second)
      first second situation context.selectedRegime criterion commonReality
      sameAdmissibility
      (firstTransfer.1 firstPrediction.1)
      (firstTransfer.2 firstPrediction.2)
      (secondTransfer.1 secondPrediction.1)
      (secondTransfer.2 secondPrediction.2)
      jointRepresentationExcluded

namespace Countermodels

def correlationWithoutPredictionBridge :
    RemoteCorrelationPredictionContext
      Unit Bool Unit Unit Unit where
  observation :=
    { predictableWithCertainty := fun _ _ _ => False
      leavesUndisturbed := fun _ _ _ => True }
  selectedExperiment := ()
  selectedLocalSubsystem := false
  selectedRemoteSubsystem := true
  selectedRegime := ()
  selectedQuantity := fun _ => True
  procedureFor := fun _ => ()
  experimentPreparedAt := fun _ _ => True
  separatedAfterPreparationAt := fun _ _ _ _ => True
  procedureAvailableAt := fun _ _ _ _ => True
  remoteCorrelationCalculatedAt := fun _ _ _ _ _ _ => True

theorem a_correlation_calculation_does_not_supply_prediction_readout :
    correlationWithoutPredictionBridge.Setup ∧
      correlationWithoutPredictionBridge.CorrelationCalculation ∧
        ¬correlationWithoutPredictionBridge.PredictionReadoutBridge := by
  refine ⟨⟨trivial, by decide, trivial, fun _ _ => trivial⟩,
    fun _ _ => trivial, ?_⟩
  intro bridge
  exact bridge
    ⟨trivial, by decide, trivial, fun _ _ => trivial⟩
    (fun _ _ => trivial) () trivial

def correlationWithoutPredictionBridgeModel :
    RemoteCorrelationCalculationModel Unit Bool Unit Unit Unit :=
  correlationWithoutPredictionBridge.selectedModel

theorem correlation_without_prediction_bridge_does_not_explain_remote_prediction :
    ¬(correlationWithoutPredictionBridgeModel
      |>.DirectStructuralRemoteCorrelationPredictionExplanationAt) := by
  intro explanation
  obtain ⟨_constraint, satisfies, _necessitates⟩ := explanation
  rcases satisfies with
    ⟨_model, _constraintSelection, _regime, _setup, _calculation,
      predictionBridge, _nonDisturbanceBridge, _selectedQuantity⟩
  exact
    a_correlation_calculation_does_not_supply_prediction_readout.2.2
      predictionBridge

/--
Certainty and non-disturbance may be declared directly even when no remote
correlation calculation has been performed. Such an occurrence does not
structurally explain itself.
-/
def remotePredictionWithoutCorrelationCalculation :
    RemoteCorrelationPredictionContext Unit Bool Unit Unit Unit where
  observation :=
    { predictableWithCertainty := fun _ _ _ => True
      leavesUndisturbed := fun _ _ _ => True }
  selectedExperiment := ()
  selectedLocalSubsystem := false
  selectedRemoteSubsystem := true
  selectedRegime := ()
  selectedQuantity := fun _ => True
  procedureFor := fun _ => ()
  experimentPreparedAt := fun _ _ => True
  separatedAfterPreparationAt := fun _ _ _ _ => True
  procedureAvailableAt := fun _ _ _ _ => True
  remoteCorrelationCalculatedAt := fun _ _ _ _ _ _ => False

def remotePredictionWithoutCorrelationCalculationModel :
    RemoteCorrelationCalculationModel Unit Bool Unit Unit Unit :=
  remotePredictionWithoutCorrelationCalculation.selectedModel

theorem remote_prediction_without_correlation_calculation_is_not_explanation :
    remotePredictionWithoutCorrelationCalculationModel.HasSelectedQuantity ∧
      remotePredictionWithoutCorrelationCalculationModel.RemoteCorrelationPrediction ∧
        ¬remotePredictionWithoutCorrelationCalculationModel.CorrelationCalculation ∧
          ¬remotePredictionWithoutCorrelationCalculation.RemoteCorrelationRouteApplicableAt
              remotePredictionWithoutCorrelationCalculationModel ∧
            ¬(remotePredictionWithoutCorrelationCalculationModel
              |>.DirectStructuralRemoteCorrelationPredictionExplanationAt) := by
  have selectedQuantity :
      remotePredictionWithoutCorrelationCalculationModel.HasSelectedQuantity :=
    ⟨(), trivial⟩
  have prediction :
      remotePredictionWithoutCorrelationCalculationModel.RemoteCorrelationPrediction := by
    intro _quantity _selected
    exact ⟨trivial, trivial⟩
  have noCalculation :
      ¬remotePredictionWithoutCorrelationCalculationModel.CorrelationCalculation := by
    intro calculation
    exact calculation () trivial
  have noRoute :
      ¬remotePredictionWithoutCorrelationCalculation.RemoteCorrelationRouteApplicableAt
        remotePredictionWithoutCorrelationCalculationModel := by
    intro route
    exact noCalculation route.2.2.1
  have noExplanation :
      ¬(remotePredictionWithoutCorrelationCalculationModel
        |>.DirectStructuralRemoteCorrelationPredictionExplanationAt) := by
    intro explanation
    obtain ⟨_constraint, satisfies, _necessitates⟩ := explanation
    rcases satisfies with
      ⟨_model, _constraintSelection, _regime, _setup, calculation,
        _predictionBridge, _nonDisturbanceBridge, _selectedQuantity⟩
    exact noCalculation calculation
  exact
    ⟨selectedQuantity, prediction, noCalculation, noRoute, noExplanation⟩

def predictionWithoutNonDisturbance :
    RemoteCorrelationPredictionContext
      Unit Bool Unit Unit Unit where
  observation :=
    { predictableWithCertainty := fun _ _ _ => True
      leavesUndisturbed := fun _ _ _ => False }
  selectedExperiment := ()
  selectedLocalSubsystem := false
  selectedRemoteSubsystem := true
  selectedRegime := ()
  selectedQuantity := fun _ => True
  procedureFor := fun _ => ()
  experimentPreparedAt := fun _ _ => True
  separatedAfterPreparationAt := fun _ _ _ _ => True
  procedureAvailableAt := fun _ _ _ _ => True
  remoteCorrelationCalculatedAt := fun _ _ _ _ _ _ => True

theorem certainty_does_not_supply_non_disturbance :
    predictionWithoutNonDisturbance.PredictionReadoutBridge ∧
      ¬predictionWithoutNonDisturbance.NonDisturbanceBridge := by
  constructor
  · intro _ _ _ _
    trivial
  · intro bridge
    exact bridge
      ⟨trivial, by decide, trivial, fun _ _ => trivial⟩ () trivial

def selectedSubsetOnly :
    RemoteCorrelationPredictionContext
      Unit Bool Bool Unit Unit where
  observation :=
    { predictableWithCertainty := fun _ quantity _ => quantity = false
      leavesUndisturbed := fun _ quantity _ => quantity = false }
  selectedExperiment := ()
  selectedLocalSubsystem := false
  selectedRemoteSubsystem := true
  selectedRegime := ()
  selectedQuantity := fun quantity => quantity = false
  procedureFor := fun _ => ()
  experimentPreparedAt := fun _ _ => True
  separatedAfterPreparationAt := fun _ _ _ _ => True
  procedureAvailableAt := fun _ _ _ _ => True
  remoteCorrelationCalculatedAt :=
    fun _ _ quantity _ _ _ => quantity = false

theorem selected_sector_prediction_does_not_cover_unselected_quantity :
    selectedSubsetOnly.EstablishedRemoteCorrelationPrediction ∧
      ¬selectedSubsetOnly.observation.predictableWithCertainty () true () := by
  constructor
  · apply
      selectedSubsetOnly
        |>.applicable_route_establishes_remote_correlation_prediction
    apply selectedSubsetOnly.setup_calculation_and_bridges_make_route_applicable
    · exact
        ⟨rfl, ⟨trivial, by decide, trivial, fun _ _ => trivial⟩,
          ⟨false, rfl⟩⟩
    · intro quantity selected
      exact selected
    · intro _ _ quantity selected
      exact selected
    · intro _ quantity selected
      exact selected
  · intro equality
    cases equality

def predictionWithoutRealityCriterion :
    RemoteCorrelationPredictionContext
      Unit Bool Unit Unit Unit where
  observation :=
    { predictableWithCertainty := fun _ _ _ => True
      leavesUndisturbed := fun _ _ _ => True }
  selectedExperiment := ()
  selectedLocalSubsystem := false
  selectedRemoteSubsystem := true
  selectedRegime := ()
  selectedQuantity := fun _ => True
  procedureFor := fun _ => ()
  experimentPreparedAt := fun _ _ => True
  separatedAfterPreparationAt := fun _ _ _ _ => True
  procedureAvailableAt := fun _ _ _ _ => True
  remoteCorrelationCalculatedAt := fun _ _ _ _ _ _ => True

/-- A compatible interpretation may still reject physical admissibility. -/
def predictionWithoutRealityCriterionInterpretation :
    RealityCriterionContext Unit Unit Unit where
  predictableWithCertainty := fun _ _ _ => True
  leavesUndisturbed := fun _ _ _ => True
  physicallyAdmissible := fun _ _ => False

theorem certainty_and_non_disturbance_do_not_supply_reality_criterion :
    predictionWithoutRealityCriterion.observation.predictableWithCertainty
        () () () ∧
      predictionWithoutRealityCriterion.observation.leavesUndisturbed
        () () () ∧
        (predictionWithoutRealityCriterion.observation
          |>.MatchesRealityCriterion
            predictionWithoutRealityCriterionInterpretation) ∧
          ¬predictionWithoutRealityCriterionInterpretation.physicallyAdmissible
            () () :=
  ⟨trivial, trivial, ⟨rfl, rfl⟩, id⟩

def vacuousBridgesWithoutPreparation :
    RemoteCorrelationPredictionContext
      Unit Bool Unit Unit Unit where
  observation :=
    { predictableWithCertainty := fun _ _ _ => False
      leavesUndisturbed := fun _ _ _ => False }
  selectedExperiment := ()
  selectedLocalSubsystem := false
  selectedRemoteSubsystem := true
  selectedRegime := ()
  selectedQuantity := fun _ => True
  procedureFor := fun _ => ()
  experimentPreparedAt := fun _ _ => False
  separatedAfterPreparationAt := fun _ _ _ _ => True
  procedureAvailableAt := fun _ _ _ _ => True
  remoteCorrelationCalculatedAt := fun _ _ _ _ _ _ => True

theorem implication_valued_bridges_without_preparation_are_not_applicable :
    vacuousBridgesWithoutPreparation.PredictionReadoutBridge ∧
      vacuousBridgesWithoutPreparation.NonDisturbanceBridge ∧
        vacuousBridgesWithoutPreparation.CorrelationCalculation ∧
          ¬vacuousBridgesWithoutPreparation.Setup ∧
            ¬vacuousBridgesWithoutPreparation.RouteApplicable ∧
              ¬(vacuousBridgesWithoutPreparation
                |>.EstablishedRemoteCorrelationPrediction) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro setup
    exact False.elim setup.1
  · intro setup
    exact False.elim setup.1
  · intro _ _
    trivial
  · intro setup
    exact setup.1
  · intro applicable
    exact applicable.2.1.1
  · intro established
    exact established.2.1.1

theorem
    implication_valued_bridges_without_preparation_do_not_exhibit_nonvacuous_remote_correlation_prediction :
    vacuousBridgesWithoutPreparation.PredictionReadoutBridge ∧
      vacuousBridgesWithoutPreparation.NonDisturbanceBridge ∧
        vacuousBridgesWithoutPreparation.CorrelationCalculation ∧
          ¬(vacuousBridgesWithoutPreparation.selectedModel
            |>.NonvacuousRemoteCorrelationPredictionAt) := by
  refine
    ⟨implication_valued_bridges_without_preparation_are_not_applicable.1,
      implication_valued_bridges_without_preparation_are_not_applicable.2.1,
      implication_valued_bridges_without_preparation_are_not_applicable.2.2.1,
      ?_⟩
  intro direct
  exact direct.1.1

/--
An empty selected-quantity sector makes every universal calculation and bridge
contract true without producing any actual remote prediction.
-/
def emptySelectedQuantityContext :
    RemoteCorrelationPredictionContext
      Unit Bool Unit Unit Unit where
  observation :=
    { predictableWithCertainty := fun _ _ _ => True
      leavesUndisturbed := fun _ _ _ => True }
  selectedExperiment := ()
  selectedLocalSubsystem := false
  selectedRemoteSubsystem := true
  selectedRegime := ()
  selectedQuantity := fun _ => False
  procedureFor := fun _ => ()
  experimentPreparedAt := fun _ _ => True
  separatedAfterPreparationAt := fun _ _ _ _ => True
  procedureAvailableAt := fun _ _ _ _ => True
  remoteCorrelationCalculatedAt := fun _ _ _ _ _ _ => True

theorem empty_selected_quantity_makes_universal_contracts_vacuous_but_blocks_route :
    emptySelectedQuantityContext.Setup ∧
      emptySelectedQuantityContext.CorrelationCalculation ∧
        emptySelectedQuantityContext.PredictionReadoutBridge ∧
          emptySelectedQuantityContext.NonDisturbanceBridge ∧
            ¬emptySelectedQuantityContext.selectedModel.HasSelectedQuantity ∧
              ¬emptySelectedQuantityContext.RouteApplicable ∧
                ¬emptySelectedQuantityContext.EstablishedRemoteCorrelationPrediction := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact
      ⟨trivial, by decide, trivial,
        fun _ selected => False.elim selected⟩
  · intro _ selected
    exact False.elim selected
  · intro _ _ _ selected
    exact False.elim selected
  · intro _ _ selected
    exact False.elim selected
  · rintro ⟨_, selected⟩
    exact selected
  · intro route
    rcases route.2.2.2.2.2 with ⟨_, selected⟩
    exact selected
  · intro established
    rcases established.2.2.2.2.2.1 with ⟨_, selected⟩
    exact selected

inductive TestTheory where
  | selected
deriving DecidableEq

inductive TestWorld where
  | selected
deriving DecidableEq

def nominalSameSubsystemContext :
    RemoteCorrelationPredictionContext
      Unit Bool Unit Unit Unit where
  observation :=
    { predictableWithCertainty := fun _ _ _ => True
      leavesUndisturbed := fun _ _ _ => True }
  selectedExperiment := ()
  selectedLocalSubsystem := false
  selectedRemoteSubsystem := false
  selectedRegime := ()
  selectedQuantity := fun _ => True
  procedureFor := fun _ => ()
  experimentPreparedAt := fun _ _ => True
  separatedAfterPreparationAt := fun _ _ _ _ => True
  procedureAvailableAt := fun _ _ _ _ => True
  remoteCorrelationCalculatedAt := fun _ _ _ _ _ _ => True

/-- Nominal separation predicates cannot make one subsystem into two. -/
theorem same_subsystem_cannot_make_remote_correlation_route_applicable :
    ¬nominalSameSubsystemContext.RemoteCorrelationRouteApplicableAt
      nominalSameSubsystemContext.selectedModel := by
  intro applicable
  exact applicable.2.1.2.1 rfl

def completedTechnicalContext :
    RemoteCorrelationPredictionContext
      Unit Bool Unit Unit Unit where
  observation :=
    { predictableWithCertainty := fun _ _ _ => True
      leavesUndisturbed := fun _ _ _ => True }
  selectedExperiment := ()
  selectedLocalSubsystem := false
  selectedRemoteSubsystem := true
  selectedRegime := ()
  selectedQuantity := fun _ => True
  procedureFor := fun _ => ()
  experimentPreparedAt := fun _ _ => True
  separatedAfterPreparationAt := fun _ _ _ _ => True
  procedureAvailableAt := fun _ _ _ _ => True
  remoteCorrelationCalculatedAt := fun _ _ _ _ _ _ => True

def completedTechnicalResult :
    completedTechnicalContext.EstablishedRemoteCorrelationPrediction :=
  completedTechnicalContext
    |>.applicable_route_establishes_remote_correlation_prediction
      (completedTechnicalContext
        |>.setup_calculation_and_bridges_make_route_applicable
          ⟨rfl, ⟨trivial, by decide, trivial, fun _ _ => trivial⟩,
            ⟨(), trivial⟩⟩
          (fun _ _ => trivial)
          (fun _ _ _ _ => trivial)
          (fun _ _ _ => trivial))

theorem completed_technical_result_exhibits_nonvacuous_remote_correlation_prediction :
    completedTechnicalContext.selectedModel
      |>.NonvacuousRemoteCorrelationPredictionAt :=
  completedTechnicalContext
    |>.established_prediction_exhibits_nonvacuous_remote_correlation_prediction
      completedTechnicalResult

/-!
The established prediction, reconstructed technical route, and ordinary
structural explanation do not determine which paper-local derivation
obtained.
-/
theorem
    completed_remote_prediction_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    completedTechnicalContext.RemoteCorrelationRouteApplicableAt
        completedTechnicalContext.selectedModel ∧
      completedTechnicalContext.EstablishedRemoteCorrelationPrediction ∧
        (completedTechnicalContext.selectedModel
            |>.DirectStructuralRemoteCorrelationPredictionExplanationAt) ∧
          ¬(completedTechnicalContext.selectedModel
            |>.DirectSourceStructuralRemoteCorrelationPredictionExplanationAt
              () (fun _ : Unit => False)) := by
  have route :=
    completedTechnicalContext
      |>.established_prediction_exposes_complete_technical_route
        completedTechnicalResult
  have ordinary :=
    completedTechnicalContext
      |>.applicable_route_realizes_structural_remote_correlation_explanation
        route
  refine ⟨route, completedTechnicalResult, ordinary, ?_⟩
  intro sourced
  exact
    completedTechnicalContext.selectedModel
      |>.source_structural_remote_correlation_explanation_exposes_derivation
        sourced

def theoryRejectsNonDisturbance :
    RemoteCorrelationPredictionInterpretation
      TestTheory TestWorld Unit Bool Unit Unit Unit where
  theoryUsesRemoteCorrelationModel := fun _ _ => True
  remoteCorrelationModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    match claim with
    | .remoteNonDisturbance _ => False
    | _ => True
  physicalClaim := fun _ _ _ => True

theorem completed_remote_prediction_does_not_supply_theory_model_grounding :
    completedTechnicalContext.EstablishedRemoteCorrelationPrediction ∧
      ¬completedTechnicalContext.TheoryModelGrounding
        theoryRejectsNonDisturbance .selected .selected := by
  refine ⟨completedTechnicalResult, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      (RemoteCorrelationPredictionClaim.remoteNonDisturbance ())
      ⟨completedTechnicalResult.1,
        fun _ =>
          (completedTechnicalResult.2.2.2.2.2.2 () trivial).2⟩
  exact transferred.2

def allRemoteCorrelationClaimsDeclaredTrue :
    RemoteCorrelationPredictionInterpretation
      TestTheory TestWorld Unit Bool Unit Unit Unit where
  theoryUsesRemoteCorrelationModel := fun _ _ => True
  remoteCorrelationModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def setupWithoutCorrelationOutput :
    RemoteCorrelationPredictionContext
      Unit Bool Unit Unit Unit where
  observation :=
    { predictableWithCertainty := fun _ _ _ => False
      leavesUndisturbed := fun _ _ _ => True }
  selectedExperiment := ()
  selectedLocalSubsystem := false
  selectedRemoteSubsystem := true
  selectedRegime := ()
  selectedQuantity := fun _ => True
  procedureFor := fun _ => ()
  experimentPreparedAt := fun _ _ => True
  separatedAfterPreparationAt := fun _ _ _ _ => True
  procedureAvailableAt := fun _ _ _ _ => True
  remoteCorrelationCalculatedAt := fun _ _ _ _ _ _ => False

def declaredGroundingWithoutCorrelationRoute :
    setupWithoutCorrelationOutput.TheoryModelGrounding
      allRemoteCorrelationClaimsDeclaredTrue
      TestTheory.selected TestWorld.selected := by
  apply
    setupWithoutCorrelationOutput
      |>.theory_model_inputs_establish_grounding
        allRemoteCorrelationClaimsDeclaredTrue
        TestTheory.selected TestWorld.selected
        setupWithoutCorrelationOutput.selectedModel
  · exact
      ⟨rfl, ⟨trivial, by decide, trivial, fun _ _ => trivial⟩,
        ⟨(), trivial⟩⟩
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_correlation_route :
    setupWithoutCorrelationOutput.TheoryModelGrounding
        allRemoteCorrelationClaimsDeclaredTrue
        TestTheory.selected TestWorld.selected ∧
      ¬setupWithoutCorrelationOutput.RemoteCorrelationRouteApplicableAt
        setupWithoutCorrelationOutput.selectedModel := by
  refine ⟨declaredGroundingWithoutCorrelationRoute, ?_⟩
  intro route
  exact route.2.2.1 () trivial

theorem
    selected_inhabited_setup_can_ground_without_correlation_output :
    setupWithoutCorrelationOutput.SelectedRemoteCorrelationSetupAt
        setupWithoutCorrelationOutput.selectedModel ∧
      setupWithoutCorrelationOutput.TheoryModelGrounding
        allRemoteCorrelationClaimsDeclaredTrue
        TestTheory.selected TestWorld.selected ∧
        ¬setupWithoutCorrelationOutput.CorrelationCalculation ∧
          ¬setupWithoutCorrelationOutput.EstablishedRemoteCorrelationPrediction := by
  refine
    ⟨⟨rfl, ⟨trivial, by decide, trivial, fun _ _ => trivial⟩,
        ⟨(), trivial⟩⟩,
      declaredGroundingWithoutCorrelationRoute, ?_, ?_⟩
  · intro calculation
    exact calculation () trivial
  · intro established
    exact established.2.2.1 () trivial

theorem correlation_outputs_without_selected_setup_cannot_ground :
    vacuousBridgesWithoutPreparation.CorrelationCalculation ∧
      vacuousBridgesWithoutPreparation.PredictionReadoutBridge ∧
        vacuousBridgesWithoutPreparation.NonDisturbanceBridge ∧
          ¬vacuousBridgesWithoutPreparation.SelectedRemoteCorrelationSetupAt
              vacuousBridgesWithoutPreparation.selectedModel ∧
            ¬vacuousBridgesWithoutPreparation.TheoryModelGrounding
              allRemoteCorrelationClaimsDeclaredTrue
              TestTheory.selected TestWorld.selected := by
  refine
    ⟨implication_valued_bridges_without_preparation_are_not_applicable.2.2.1,
      implication_valued_bridges_without_preparation_are_not_applicable.1,
      implication_valued_bridges_without_preparation_are_not_applicable.2.1,
      ?_, ?_⟩
  · intro setup
    exact setup.2.1.1
  · intro grounding
    exact
      (vacuousBridgesWithoutPreparation
        |>.theory_model_grounding_exposes_selected_remote_correlation_setup
          grounding).2.1.1

theorem theory_and_world_prediction_claims_do_not_reconstruct_correlation_route :
    let semantic :=
      vacuousBridgesWithoutPreparation.toTheoryModelContext
        allRemoteCorrelationClaimsDeclaredTrue
    let theory :=
      remoteCorrelationTheoryAt TestTheory.selected
        vacuousBridgesWithoutPreparation.selectedModel
    let world :=
      remoteCorrelationWorldAt TestWorld.selected
        vacuousBridgesWithoutPreparation.selectedModel
    (∀ claim, semantic.theoryEntails theory claim ()) ∧
      (∀ claim, semantic.trueIn world claim ()) ∧
        ¬(vacuousBridgesWithoutPreparation
          |>.EstablishedRemoteCorrelationPrediction) := by
  dsimp
  constructor
  · intro claim
    exact ⟨trivial, trivial⟩
  · constructor
    · intro claim
      exact ⟨trivial, trivial⟩
    · exact
        implication_valued_bridges_without_preparation_are_not_applicable.2.2.2.2.2

/-- A context used to audit every component retained by exact model equality. -/
def selectedSemanticsContext :
    RemoteCorrelationPredictionContext Bool Bool Bool Bool Bool where
  observation :=
    { predictableWithCertainty :=
        fun procedure quantity regime =>
          procedure = false ∧ quantity = false ∧ regime = false
      leavesUndisturbed :=
        fun procedure quantity regime =>
          procedure = false ∧ quantity = false ∧ regime = false }
  selectedExperiment := false
  selectedLocalSubsystem := false
  selectedRemoteSubsystem := true
  selectedRegime := false
  selectedQuantity := fun quantity => quantity = false
  procedureFor := fun quantity => quantity
  experimentPreparedAt :=
    fun experiment regime => experiment = false ∧ regime = false
  separatedAfterPreparationAt :=
    fun experiment localSubsystem remoteSubsystem regime =>
      experiment = false ∧ localSubsystem = false ∧
        remoteSubsystem = true ∧ regime = false
  procedureAvailableAt :=
    fun procedure localSubsystem experiment regime =>
      procedure = false ∧ localSubsystem = false ∧
        experiment = false ∧ regime = false
  remoteCorrelationCalculatedAt :=
    fun procedure localSubsystem quantity remoteSubsystem experiment regime =>
      procedure = false ∧ localSubsystem = false ∧ quantity = false ∧
        remoteSubsystem = true ∧ experiment = false ∧ regime = false

def selectedSemanticsModel :
    RemoteCorrelationCalculationModel Bool Bool Bool Bool Bool :=
  selectedSemanticsContext.selectedModel

/-- One optional interpretation admits the selected remote quantity. -/
def admittedSelectedSemanticsReality :
    RealityCriterionContext Bool Bool Bool where
  predictableWithCertainty :=
    selectedSemanticsModel.observation.predictableWithCertainty
  leavesUndisturbed :=
    selectedSemanticsModel.observation.leavesUndisturbed
  physicallyAdmissible :=
    fun quantity regime => quantity = false ∧ regime = false

/-- The same operational observations can reject every reality assignment. -/
def rejectedSelectedSemanticsReality :
    RealityCriterionContext Bool Bool Bool where
  predictableWithCertainty :=
    selectedSemanticsModel.observation.predictableWithCertainty
  leavesUndisturbed :=
    selectedSemanticsModel.observation.leavesUndisturbed
  physicallyAdmissible := fun _ _ => False

def changedExperimentModel :
    RemoteCorrelationCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with experiment := true }

def changedLocalSubsystemModel :
    RemoteCorrelationCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with localSubsystem := true }

def changedRemoteSubsystemModel :
    RemoteCorrelationCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with remoteSubsystem := false }

def changedRegimeModel :
    RemoteCorrelationCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with regime := true }

def changedPredictabilityModel :
    RemoteCorrelationCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      observation :=
        { selectedSemanticsModel.observation with
          predictableWithCertainty := fun _ _ _ => False } }

def changedNonDisturbanceModel :
    RemoteCorrelationCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      observation :=
        { selectedSemanticsModel.observation with
          leavesUndisturbed := fun _ _ _ => False } }

def changedSelectedQuantityModel :
    RemoteCorrelationCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with selectedQuantity := fun _ => False }

def changedProcedureAssignmentModel :
    RemoteCorrelationCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with procedureFor := fun _ => true }

def changedPreparationRelationModel :
    RemoteCorrelationCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      experimentPreparedAt := fun _ _ => False }

def changedSeparationRelationModel :
    RemoteCorrelationCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      separatedAfterPreparationAt := fun _ _ _ _ => False }

def changedProcedureAvailabilityModel :
    RemoteCorrelationCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      procedureAvailableAt := fun _ _ _ _ => False }

def changedCorrelationCalculationModel :
    RemoteCorrelationCalculationModel Bool Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      remoteCorrelationCalculatedAt := fun _ _ _ _ _ _ => False }

theorem selected_remote_correlation_indices_are_distinct :
    selectedSemanticsContext.SelectedRemoteCorrelationSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedRemoteCorrelationSemanticsAt
        changedExperimentModel) ∧
      (¬selectedSemanticsContext.SelectedRemoteCorrelationSemanticsAt
        changedLocalSubsystemModel) ∧
      (¬selectedSemanticsContext.SelectedRemoteCorrelationSemanticsAt
        changedRemoteSubsystemModel) ∧
        ¬selectedSemanticsContext.SelectedRemoteCorrelationSemanticsAt
          changedRegimeModel := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed :=
      congrArg
        (fun model => model.experiment)
        selected
    simp [
      changedExperimentModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.localSubsystem)
        selected
    simp [
      changedLocalSubsystemModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.remoteSubsystem)
        selected
    simp [
      changedRemoteSubsystemModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.regime)
        selected
    simp [
      changedRegimeModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem selected_remote_correlation_relations_are_not_semantically_inert :
    (¬selectedSemanticsContext.SelectedRemoteCorrelationSemanticsAt
        changedPredictabilityModel) ∧
      (¬selectedSemanticsContext.SelectedRemoteCorrelationSemanticsAt
        changedNonDisturbanceModel) ∧
      (¬selectedSemanticsContext.SelectedRemoteCorrelationSemanticsAt
        changedSelectedQuantityModel) ∧
      (¬selectedSemanticsContext.SelectedRemoteCorrelationSemanticsAt
        changedProcedureAssignmentModel) ∧
      (¬selectedSemanticsContext.SelectedRemoteCorrelationSemanticsAt
        changedPreparationRelationModel) ∧
      (¬selectedSemanticsContext.SelectedRemoteCorrelationSemanticsAt
        changedSeparationRelationModel) ∧
      (¬selectedSemanticsContext.SelectedRemoteCorrelationSemanticsAt
        changedProcedureAvailabilityModel) ∧
      ¬selectedSemanticsContext.SelectedRemoteCorrelationSemanticsAt
        changedCorrelationCalculationModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.observation.predictableWithCertainty false false false)
        selected
    simp [
      changedPredictabilityModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.observation.leavesUndisturbed false false false)
        selected
    simp [
      changedNonDisturbanceModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.selectedQuantity false)
        selected
    simp [
      changedSelectedQuantityModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.procedureFor false)
        selected
    simp [
      changedProcedureAssignmentModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model => model.experimentPreparedAt false false)
        selected
    simp [
      changedPreparationRelationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.separatedAfterPreparationAt false false true false)
        selected
    simp [
      changedSeparationRelationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.procedureAvailableAt false false false false)
        selected
    simp [
      changedProcedureAvailabilityModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.remoteCorrelationCalculatedAt
            false false false true false false)
        selected
    simp [
      changedCorrelationCalculationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, modelAt] at changed

theorem selected_remote_correlation_indices_and_relations_are_not_semantically_inert :
    (selectedSemanticsContext.SelectedRemoteCorrelationSemanticsAt
        selectedSemanticsModel ∧
      (¬selectedSemanticsContext.SelectedRemoteCorrelationSemanticsAt
        changedExperimentModel) ∧
      (¬selectedSemanticsContext.SelectedRemoteCorrelationSemanticsAt
        changedLocalSubsystemModel) ∧
      (¬selectedSemanticsContext.SelectedRemoteCorrelationSemanticsAt
        changedRemoteSubsystemModel) ∧
        ¬selectedSemanticsContext.SelectedRemoteCorrelationSemanticsAt
          changedRegimeModel) ∧
    ((¬selectedSemanticsContext.SelectedRemoteCorrelationSemanticsAt
        changedPredictabilityModel) ∧
      (¬selectedSemanticsContext.SelectedRemoteCorrelationSemanticsAt
        changedNonDisturbanceModel) ∧
      (¬selectedSemanticsContext.SelectedRemoteCorrelationSemanticsAt
        changedSelectedQuantityModel) ∧
      (¬selectedSemanticsContext.SelectedRemoteCorrelationSemanticsAt
        changedProcedureAssignmentModel) ∧
      (¬selectedSemanticsContext.SelectedRemoteCorrelationSemanticsAt
        changedPreparationRelationModel) ∧
      (¬selectedSemanticsContext.SelectedRemoteCorrelationSemanticsAt
        changedSeparationRelationModel) ∧
      (¬selectedSemanticsContext.SelectedRemoteCorrelationSemanticsAt
        changedProcedureAvailabilityModel) ∧
      ¬selectedSemanticsContext.SelectedRemoteCorrelationSemanticsAt
        changedCorrelationCalculationModel) :=
  ⟨selected_remote_correlation_indices_are_distinct,
    selected_remote_correlation_relations_are_not_semantically_inert⟩

/--
The finite audit model carries one actual selected quantity and realizes the
entire remote-correlation route at its own physical indices.
-/
theorem
    selected_semantics_model_exhibits_nonvacuous_remote_correlation_prediction :
    selectedSemanticsModel.NonvacuousRemoteCorrelationPredictionAt := by
  simp [
    RemoteCorrelationCalculationModel.NonvacuousRemoteCorrelationPredictionAt,
    RemoteCorrelationCalculationModel.HasSelectedQuantity,
    RemoteCorrelationCalculationModel.Setup,
    RemoteCorrelationCalculationModel.CorrelationCalculation,
    RemoteCorrelationCalculationModel.PredictionReadoutBridge,
    RemoteCorrelationCalculationModel.NonDisturbanceBridge,
    RemoteCorrelationCalculationModel.RemoteCorrelationPrediction,
    selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

theorem
    all_selected_remote_correlation_indices_directly_change_nonvacuous_result :
    selectedSemanticsModel.NonvacuousRemoteCorrelationPredictionAt ∧
      (¬changedExperimentModel.NonvacuousRemoteCorrelationPredictionAt) ∧
      (¬changedLocalSubsystemModel.NonvacuousRemoteCorrelationPredictionAt) ∧
      (¬changedRemoteSubsystemModel.NonvacuousRemoteCorrelationPredictionAt) ∧
        ¬changedRegimeModel.NonvacuousRemoteCorrelationPredictionAt := by
  refine
    ⟨selected_semantics_model_exhibits_nonvacuous_remote_correlation_prediction,
      ?_, ?_, ?_, ?_⟩ <;>
    simp [
      RemoteCorrelationCalculationModel.NonvacuousRemoteCorrelationPredictionAt,
      RemoteCorrelationCalculationModel.HasSelectedQuantity,
      RemoteCorrelationCalculationModel.Setup,
      RemoteCorrelationCalculationModel.CorrelationCalculation,
      RemoteCorrelationCalculationModel.PredictionReadoutBridge,
      RemoteCorrelationCalculationModel.NonDisturbanceBridge,
      RemoteCorrelationCalculationModel.RemoteCorrelationPrediction,
      changedExperimentModel, changedLocalSubsystemModel,
      changedRemoteSubsystemModel, changedRegimeModel,
      selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

/--
Every route-used relation family changes the direct result. Physical
admissibility is deliberately excluded: it belongs to the later EPR reality
criterion, not to the EPR/Bell remote-prediction route shared here.
-/
theorem
    all_route_used_remote_correlation_relations_directly_change_nonvacuous_result :
    selectedSemanticsModel.NonvacuousRemoteCorrelationPredictionAt ∧
      (¬changedPredictabilityModel.NonvacuousRemoteCorrelationPredictionAt) ∧
      (¬changedNonDisturbanceModel.NonvacuousRemoteCorrelationPredictionAt) ∧
      (¬changedSelectedQuantityModel.NonvacuousRemoteCorrelationPredictionAt) ∧
      (¬changedProcedureAssignmentModel.NonvacuousRemoteCorrelationPredictionAt) ∧
      (¬changedPreparationRelationModel.NonvacuousRemoteCorrelationPredictionAt) ∧
      (¬changedSeparationRelationModel.NonvacuousRemoteCorrelationPredictionAt) ∧
      (¬changedProcedureAvailabilityModel.NonvacuousRemoteCorrelationPredictionAt) ∧
        ¬changedCorrelationCalculationModel.NonvacuousRemoteCorrelationPredictionAt := by
  refine
    ⟨selected_semantics_model_exhibits_nonvacuous_remote_correlation_prediction,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [
      RemoteCorrelationCalculationModel.NonvacuousRemoteCorrelationPredictionAt,
      RemoteCorrelationCalculationModel.HasSelectedQuantity,
      RemoteCorrelationCalculationModel.Setup,
      RemoteCorrelationCalculationModel.CorrelationCalculation,
      RemoteCorrelationCalculationModel.PredictionReadoutBridge,
      RemoteCorrelationCalculationModel.NonDisturbanceBridge,
      RemoteCorrelationCalculationModel.RemoteCorrelationPrediction,
      changedPredictabilityModel, changedNonDisturbanceModel,
      changedSelectedQuantityModel, changedProcedureAssignmentModel,
      changedPreparationRelationModel, changedSeparationRelationModel,
      changedProcedureAvailabilityModel, changedCorrelationCalculationModel,
      selectedSemanticsModel, selectedSemanticsContext, selectedModel, modelAt]

/--
The exact same completed technical model admits two operationally identical
philosophical interpretations that disagree about physical admissibility.
-/
theorem physical_admissibility_is_downstream_of_nonvacuous_remote_prediction :
    selectedSemanticsModel.NonvacuousRemoteCorrelationPredictionAt ∧
      (selectedSemanticsModel.observation
          |>.MatchesRealityCriterion admittedSelectedSemanticsReality) ∧
        (selectedSemanticsModel.observation
            |>.MatchesRealityCriterion rejectedSelectedSemanticsReality) ∧
          admittedSelectedSemanticsReality.physicallyAdmissible false false ∧
            ¬rejectedSelectedSemanticsReality.physicallyAdmissible
              false false :=
  ⟨selected_semantics_model_exhibits_nonvacuous_remote_correlation_prediction,
    ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, id⟩

inductive PhysicalRemoteCorrelationExperiment where
  | eprContinuousVariablePair
  | bellSingletSpinPair
deriving DecidableEq

inductive PhysicalRemoteSubsystem where
  | eprLeftParticle
  | eprRightParticle
  | bellLeftSpin
  | bellRightSpin
deriving DecidableEq

inductive PhysicalRemoteQuantity where
  | remotePosition
  | remoteMomentum
  | remoteSpinAlongA
  | remoteSpinAlongB
deriving DecidableEq

inductive PhysicalRemoteProcedure where
  | leftPositionMeasurement
  | leftMomentumMeasurement
  | leftSpinAlongA
  | leftSpinAlongB
deriving DecidableEq

inductive PhysicalRemoteCorrelationRegime where
  | spatiallySeparatedCanonicalPair
  | separatedSingletCorrelations
deriving DecidableEq

def physicalRemoteProcedureFor :
    PhysicalRemoteQuantity → PhysicalRemoteProcedure
  | .remotePosition => .leftPositionMeasurement
  | .remoteMomentum => .leftMomentumMeasurement
  | .remoteSpinAlongA => .leftSpinAlongA
  | .remoteSpinAlongB => .leftSpinAlongB

def physicalEprRemoteCorrelationContext :
    RemoteCorrelationPredictionContext
      PhysicalRemoteCorrelationExperiment PhysicalRemoteSubsystem
      PhysicalRemoteQuantity PhysicalRemoteProcedure
      PhysicalRemoteCorrelationRegime where
  observation := {
    predictableWithCertainty := fun procedure quantity regime =>
      match procedure, quantity, regime with
      | .leftPositionMeasurement, .remotePosition,
          .spatiallySeparatedCanonicalPair => True
      | .leftMomentumMeasurement, .remoteMomentum,
          .spatiallySeparatedCanonicalPair => True
      | .leftSpinAlongA, .remoteSpinAlongA,
          .separatedSingletCorrelations => True
      | .leftSpinAlongB, .remoteSpinAlongB,
          .separatedSingletCorrelations => True
      | _, _, _ => False
    leavesUndisturbed := fun procedure quantity regime =>
      match procedure, quantity, regime with
      | .leftPositionMeasurement, .remotePosition,
          .spatiallySeparatedCanonicalPair => True
      | .leftMomentumMeasurement, .remoteMomentum,
          .spatiallySeparatedCanonicalPair => True
      | .leftSpinAlongA, .remoteSpinAlongA,
          .separatedSingletCorrelations => True
      | .leftSpinAlongB, .remoteSpinAlongB,
          .separatedSingletCorrelations => True
      | _, _, _ => False
  }
  selectedExperiment := .eprContinuousVariablePair
  selectedLocalSubsystem := .eprLeftParticle
  selectedRemoteSubsystem := .eprRightParticle
  selectedRegime := .spatiallySeparatedCanonicalPair
  selectedQuantity := fun quantity =>
    match quantity with
    | .remotePosition | .remoteMomentum => True
    | _ => False
  procedureFor := physicalRemoteProcedureFor
  experimentPreparedAt := fun experiment regime =>
    match experiment, regime with
    | .eprContinuousVariablePair, .spatiallySeparatedCanonicalPair => True
    | .bellSingletSpinPair, .separatedSingletCorrelations => True
    | _, _ => False
  separatedAfterPreparationAt := fun experiment localSubsystem remote regime =>
    match experiment, localSubsystem, remote, regime with
    | .eprContinuousVariablePair, .eprLeftParticle, .eprRightParticle,
        .spatiallySeparatedCanonicalPair => True
    | .bellSingletSpinPair, .bellLeftSpin, .bellRightSpin,
        .separatedSingletCorrelations => True
    | _, _, _, _ => False
  procedureAvailableAt := fun procedure localSubsystem experiment regime =>
    match procedure, localSubsystem, experiment, regime with
    | .leftPositionMeasurement, .eprLeftParticle,
        .eprContinuousVariablePair, .spatiallySeparatedCanonicalPair => True
    | .leftMomentumMeasurement, .eprLeftParticle,
        .eprContinuousVariablePair, .spatiallySeparatedCanonicalPair => True
    | .leftSpinAlongA, .bellLeftSpin, .bellSingletSpinPair,
        .separatedSingletCorrelations => True
    | .leftSpinAlongB, .bellLeftSpin, .bellSingletSpinPair,
        .separatedSingletCorrelations => True
    | _, _, _, _ => False
  remoteCorrelationCalculatedAt :=
    fun procedure localSubsystem quantity remote experiment regime =>
      match procedure, localSubsystem, quantity, remote, experiment, regime with
      | .leftPositionMeasurement, .eprLeftParticle, .remotePosition,
          .eprRightParticle, .eprContinuousVariablePair,
          .spatiallySeparatedCanonicalPair => True
      | .leftMomentumMeasurement, .eprLeftParticle, .remoteMomentum,
          .eprRightParticle, .eprContinuousVariablePair,
          .spatiallySeparatedCanonicalPair => True
      | .leftSpinAlongA, .bellLeftSpin, .remoteSpinAlongA,
          .bellRightSpin, .bellSingletSpinPair,
          .separatedSingletCorrelations => True
      | .leftSpinAlongB, .bellLeftSpin, .remoteSpinAlongB,
          .bellRightSpin, .bellSingletSpinPair,
          .separatedSingletCorrelations => True
      | _, _, _, _, _, _ => False

/-- EPR's extra reality assignment is external to either technical model. -/
def physicalEprRemoteRealityInterpretation :
    RealityCriterionContext
      PhysicalRemoteQuantity PhysicalRemoteProcedure
        PhysicalRemoteCorrelationRegime where
  predictableWithCertainty :=
    physicalEprRemoteCorrelationContext.observation.predictableWithCertainty
  leavesUndisturbed :=
    physicalEprRemoteCorrelationContext.observation.leavesUndisturbed
  physicallyAdmissible := fun quantity regime =>
    match quantity, regime with
    | .remotePosition, .spatiallySeparatedCanonicalPair => True
    | .remoteMomentum, .spatiallySeparatedCanonicalPair => True
    | _, _ => False

def physicalEprRemoteCorrelationModel :=
  physicalEprRemoteCorrelationContext.selectedModel

def physicalPredictionWithoutCalculatedCorrelationContext :=
  { physicalEprRemoteCorrelationContext with
    remoteCorrelationCalculatedAt :=
      fun procedure localSubsystem quantity remote experiment regime =>
        match procedure, localSubsystem, quantity, remote, experiment, regime with
        | .leftSpinAlongA, .bellLeftSpin, .remoteSpinAlongA,
            .bellRightSpin, .bellSingletSpinPair,
            .separatedSingletCorrelations => True
        | .leftSpinAlongB, .bellLeftSpin, .remoteSpinAlongB,
            .bellRightSpin, .bellSingletSpinPair,
            .separatedSingletCorrelations => True
        | _, _, _, _, _, _ => False }

def physicalPredictionWithoutCalculatedCorrelationModel :=
  physicalPredictionWithoutCalculatedCorrelationContext.selectedModel

def physicalPredictionWithoutNonDisturbanceContext :=
  { physicalEprRemoteCorrelationContext with
    observation :=
      { physicalEprRemoteCorrelationContext.observation with
        leavesUndisturbed := fun procedure quantity regime =>
          match procedure, quantity, regime with
          | .leftSpinAlongA, .remoteSpinAlongA,
              .separatedSingletCorrelations => True
          | .leftSpinAlongB, .remoteSpinAlongB,
              .separatedSingletCorrelations => True
          | _, _, _ => False } }

def physicalPredictionWithoutNonDisturbanceModel :=
  physicalPredictionWithoutNonDisturbanceContext.selectedModel

def physicalEmptyRemoteQuantityContext :=
  { physicalEprRemoteCorrelationContext with
    selectedQuantity := fun _ => False }

def physicalEmptyRemoteQuantityModel :=
  physicalEmptyRemoteQuantityContext.selectedModel

def bellSingletRemoteCorrelationControlContext :
    RemoteCorrelationPredictionContext
      PhysicalRemoteCorrelationExperiment PhysicalRemoteSubsystem
      PhysicalRemoteQuantity PhysicalRemoteProcedure
      PhysicalRemoteCorrelationRegime :=
  { physicalEprRemoteCorrelationContext with
    selectedExperiment := .bellSingletSpinPair
    selectedLocalSubsystem := .bellLeftSpin
    selectedRemoteSubsystem := .bellRightSpin
    selectedRegime := .separatedSingletCorrelations
    selectedQuantity := fun quantity =>
      match quantity with
      | .remoteSpinAlongA | .remoteSpinAlongB => True
      | _ => False }

def bellSingletRemoteCorrelationControlModel :=
  bellSingletRemoteCorrelationControlContext.selectedModel

theorem
    remote_correlations_distinguish_experiments_subsystems_observables_disturbance_and_singlet_controls :
    physicalEprRemoteCorrelationModel.experiment ≠
        bellSingletRemoteCorrelationControlModel.experiment ∧
      physicalEprRemoteCorrelationModel.localSubsystem ≠
          physicalEprRemoteCorrelationModel.remoteSubsystem ∧
        physicalEprRemoteCorrelationModel.procedureFor .remotePosition ≠
            physicalEprRemoteCorrelationModel.procedureFor .remoteMomentum ∧
          physicalEprRemoteCorrelationModel.selectedQuantity .remotePosition ∧
            physicalEprRemoteCorrelationModel.selectedQuantity .remoteMomentum ∧
              physicalPredictionWithoutCalculatedCorrelationModel.observation.predictableWithCertainty
                  .leftPositionMeasurement .remotePosition
                    .spatiallySeparatedCanonicalPair ∧
                ¬physicalPredictionWithoutCalculatedCorrelationModel.remoteCorrelationCalculatedAt
                    .leftPositionMeasurement .eprLeftParticle .remotePosition
                      .eprRightParticle .eprContinuousVariablePair
                        .spatiallySeparatedCanonicalPair ∧
                  ¬physicalPredictionWithoutNonDisturbanceModel.observation.leavesUndisturbed
                      .leftPositionMeasurement .remotePosition
                        .spatiallySeparatedCanonicalPair ∧
                    ¬physicalEmptyRemoteQuantityModel.NonvacuousRemoteCorrelationPredictionAt ∧
                      (physicalEprRemoteCorrelationModel.observation
                          |>.MatchesRealityCriterion
                            physicalEprRemoteRealityInterpretation) ∧
                        ¬physicalEprRemoteRealityInterpretation.physicallyAdmissible
                            .remoteSpinAlongA .separatedSingletCorrelations ∧
                          physicalEprRemoteCorrelationContext.EstablishedRemoteCorrelationPredictionAt
                              physicalEprRemoteCorrelationModel ∧
                            bellSingletRemoteCorrelationControlContext.EstablishedRemoteCorrelationPredictionAt
                                bellSingletRemoteCorrelationControlModel := by
  have eprSetup : physicalEprRemoteCorrelationModel.Setup := by
    refine ⟨trivial, by decide, trivial, ?_⟩
    intro quantity selected
    cases quantity <;>
      simp [physicalEprRemoteCorrelationModel,
        physicalEprRemoteCorrelationContext,
        physicalRemoteProcedureFor, selectedModel, modelAt] at selected ⊢
  have eprCalculation : physicalEprRemoteCorrelationModel.CorrelationCalculation := by
    intro quantity selected
    cases quantity <;>
      simp [physicalEprRemoteCorrelationModel,
        physicalEprRemoteCorrelationContext,
        physicalRemoteProcedureFor, selectedModel, modelAt] at selected ⊢
  have eprPrediction : physicalEprRemoteCorrelationModel.PredictionReadoutBridge := by
    intro _setup _calculation quantity selected
    cases quantity <;>
      simp [physicalEprRemoteCorrelationModel,
        physicalEprRemoteCorrelationContext,
        physicalRemoteProcedureFor, selectedModel, modelAt] at selected ⊢
  have eprNonDisturbance : physicalEprRemoteCorrelationModel.NonDisturbanceBridge := by
    intro _setup quantity selected
    cases quantity <;>
      simp [physicalEprRemoteCorrelationModel,
        physicalEprRemoteCorrelationContext,
        physicalRemoteProcedureFor, selectedModel, modelAt] at selected ⊢
  have eprRemotePrediction :
      physicalEprRemoteCorrelationModel.RemoteCorrelationPrediction := by
    intro quantity selected
    cases quantity <;>
      simp [physicalEprRemoteCorrelationModel,
        physicalEprRemoteCorrelationContext,
        physicalRemoteProcedureFor, selectedModel, modelAt] at selected ⊢
  have eprEstablished :
      physicalEprRemoteCorrelationContext.EstablishedRemoteCorrelationPredictionAt
        physicalEprRemoteCorrelationModel :=
    ⟨rfl, eprSetup, eprCalculation, eprPrediction,
      eprNonDisturbance, ⟨.remotePosition, trivial⟩,
      eprRemotePrediction⟩
  have bellSetup : bellSingletRemoteCorrelationControlModel.Setup := by
    refine ⟨trivial, by decide, trivial, ?_⟩
    intro quantity selected
    cases quantity <;>
      simp [bellSingletRemoteCorrelationControlModel,
        bellSingletRemoteCorrelationControlContext,
        physicalEprRemoteCorrelationContext,
        physicalRemoteProcedureFor, selectedModel, modelAt] at selected ⊢
  have bellCalculation :
      bellSingletRemoteCorrelationControlModel.CorrelationCalculation := by
    intro quantity selected
    cases quantity <;>
      simp [bellSingletRemoteCorrelationControlModel,
        bellSingletRemoteCorrelationControlContext,
        physicalEprRemoteCorrelationContext,
        physicalRemoteProcedureFor, selectedModel, modelAt] at selected ⊢
  have bellPrediction :
      bellSingletRemoteCorrelationControlModel.PredictionReadoutBridge := by
    intro _setup _calculation quantity selected
    cases quantity <;>
      simp [bellSingletRemoteCorrelationControlModel,
        bellSingletRemoteCorrelationControlContext,
        physicalEprRemoteCorrelationContext,
        physicalRemoteProcedureFor, selectedModel, modelAt] at selected ⊢
  have bellNonDisturbance :
      bellSingletRemoteCorrelationControlModel.NonDisturbanceBridge := by
    intro _setup quantity selected
    cases quantity <;>
      simp [bellSingletRemoteCorrelationControlModel,
        bellSingletRemoteCorrelationControlContext,
        physicalEprRemoteCorrelationContext,
        physicalRemoteProcedureFor, selectedModel, modelAt] at selected ⊢
  have bellRemotePrediction :
      bellSingletRemoteCorrelationControlModel.RemoteCorrelationPrediction := by
    intro quantity selected
    cases quantity <;>
      simp [bellSingletRemoteCorrelationControlModel,
        bellSingletRemoteCorrelationControlContext,
        physicalEprRemoteCorrelationContext,
        physicalRemoteProcedureFor, selectedModel, modelAt] at selected ⊢
  have bellEstablished :
      bellSingletRemoteCorrelationControlContext.EstablishedRemoteCorrelationPredictionAt
        bellSingletRemoteCorrelationControlModel :=
    ⟨rfl, bellSetup, bellCalculation, bellPrediction,
      bellNonDisturbance, ⟨.remoteSpinAlongA, trivial⟩,
      bellRemotePrediction⟩
  refine ⟨by decide, by decide, by decide, trivial, trivial,
    trivial, id, id, ?_, ⟨rfl, rfl⟩, id,
    eprEstablished, bellEstablished⟩
  intro nonvacuous
  rcases nonvacuous.2.2.2.2.1 with ⟨_quantity, selected⟩
  exact selected

open PhysicsLogic.Philosophy.EpistemicStatus

inductive PhysicalRemoteCorrelationSource where
  | epr1935
  | bell1964
deriving DecidableEq, Repr

inductive PhysicalRemoteCorrelationSourceDerivation where
  | alternativePositionMomentumConditionalWavefunctions
  | singletPredeterminationAndThreeSettingLocalityInequality
deriving DecidableEq, Repr

inductive PhysicalRemoteCorrelationSourceBranch where
  | eprSeparatedPositionPrediction
  | eprSeparatedMomentumPrediction
  | eprDistributionalContinuumIdealization
  | eprNoncommutingAlternativeMeasurements
  | eprConditionalCompletenessObstruction
  | bellSingletSameSettingAnticorrelation
  | bellLocalResponseAndNormalizedDistribution
  | bellOriginalThreeSettingViolation
  | bellLocalIllustrationVersusExactQuantumCorrelation
  | bellNonlocalCompletionAndQualifiedInfluence
deriving DecidableEq, Repr

inductive PhysicalRemoteCorrelationScopeClaim where
  | eprProcedureRelativePositionReality
  | eprProcedureRelativeMomentumReality
  | eprConditionalWavefunctionIncompleteness
  | eprCompletedReplacementTheory
  | bellLocalSingletCompletionExcluded
  | bellNonlocalHiddenVariableCompletionPossible
  | bellAllHiddenVariableCompletionsExcluded
  | certaintyAloneSuppliesNoDisturbance
  | distinctLocalMeasurementsActuallyPerformedTogether
  | eprRealityCriterionIsNecessaryAndSufficient
  | commonRemoteRealityFollowsWithoutSeparability
  | perfectAnticorrelationAloneImpliesBellViolation
  | localIllustrationReproducesAllSingletAngles
  | bellInequalityViolationProvidesOperationalSignalling
  | distantDependenceAloneProvesInstantaneousInfluence
  | proposedFastSettingTestCanBePerformed
  | proposedFastSettingTestAlreadyPerformed
  | eprIdealContinuumStateSquareNormalizable
  | eprFiniteResolutionRegularizationDerived
deriving DecidableEq, Repr

/-- Actual EPR/Bell values and qualifications, without embedded conclusions. -/
structure PhysicalSourceRemoteCorrelationReadout where
  source : PhysicalRemoteCorrelationSource
  derivation : PhysicalRemoteCorrelationSourceDerivation
  branch : PhysicalRemoteCorrelationSourceBranch
  model :
    RemoteCorrelationCalculationModel
      PhysicalRemoteCorrelationExperiment PhysicalRemoteSubsystem
        PhysicalRemoteQuantity PhysicalRemoteProcedure
          PhysicalRemoteCorrelationRegime
  interactionBeginningValue : Real
  interactionEndingValue : Real
  remoteMeasurementTimeValue : Real
  localPositionValue : Real
  remotePositionValue : Real
  positionOffsetValue : Real
  localMomentumValue : Real
  remoteMomentumValue : Real
  reducedPlanckConstantValue : Real
  canonicalCommutatorMagnitudeValue : Real
  positionPredictionProbabilityValue : Real
  momentumPredictionProbabilityValue : Real
  positionConditionalStateIdentifier : Nat
  momentumConditionalStateIdentifier : Nat
  leftSpinOutcomeValue : Real
  rightSameSettingSpinOutcomeValue : Real
  normalizedHiddenVariableWeightValue : Real
  hiddenVariableDensityValue : Real
  settingABDotProductValue : Real
  settingACDotProductValue : Real
  settingBCDotProductValue : Real
  quantumCorrelationABValue : Real
  quantumCorrelationACValue : Real
  quantumCorrelationBCValue : Real
  sameSettingCorrelationValue : Real
  bellDifferenceMagnitudeValue : Real
  bellLocalUpperBoundValue : Real
  selectedAngleFractionOfPiValue : Real
  localIllustrationCorrelationValue : Real
  distributionalContinuumStateUsed : Bool
  idealContinuumStateSquareNormalizable : Bool
  finiteResolutionRegularizationSupplied : Bool
  interactionEndedBeforeMeasurement : Bool
  distinctLocalProceduresAvailable : Bool
  bothIncompatibleProceduresActuallyPerformed : Bool
  remoteSubsystemNonDisturbanceAssumed : Bool
  commonRemotePhysicalSituationAssumed : Bool
  realityCriterionOnlySufficient : Bool
  commonRealityBridgeSupplied : Bool
  jointWavefunctionRepresentationAvailable : Bool
  wavefunctionCompletenessConditionApplied : Bool
  completeReplacementTheoryConstructed : Bool
  singletPreparationRetained : Bool
  exactSameSettingAnticorrelationRetained : Bool
  settingLocalResponseAssumed : Bool
  settingIndependentHiddenVariableDistributionAssumed : Bool
  sharedHiddenVariableDistributionNormalized : Bool
  localIllustrationExactlyReproducesAllSingletAngles : Bool
  nonlocalCompletionCanReproduceQuantumCorrelations : Bool
  allHiddenVariablesExcluded : Bool
  operationalSuperluminalSignallingDerived : Bool
  instantaneousInfluenceDerivedWithoutExtraDynamics : Bool
  fastSettingExperimentActuallyPerformed : Bool

def PhysicalEPRSeparatedPositionPredictionAt
    (readout : PhysicalSourceRemoteCorrelationReadout) : Prop :=
  readout.source = .epr1935 ∧
    readout.derivation = .alternativePositionMomentumConditionalWavefunctions ∧
      readout.branch = .eprSeparatedPositionPrediction ∧
        readout.model = physicalEprRemoteCorrelationModel ∧
          readout.interactionBeginningValue < readout.interactionEndingValue ∧
            readout.interactionEndingValue <
                readout.remoteMeasurementTimeValue ∧
              readout.remotePositionValue =
                  readout.localPositionValue + readout.positionOffsetValue ∧
                readout.positionPredictionProbabilityValue = 1 ∧
                  readout.interactionEndedBeforeMeasurement = true ∧
                    readout.remoteSubsystemNonDisturbanceAssumed = true

def PhysicalEPRSeparatedMomentumPredictionAt
    (readout : PhysicalSourceRemoteCorrelationReadout) : Prop :=
  readout.source = .epr1935 ∧
    readout.derivation = .alternativePositionMomentumConditionalWavefunctions ∧
      readout.branch = .eprSeparatedMomentumPrediction ∧
        readout.model = physicalEprRemoteCorrelationModel ∧
          readout.interactionEndingValue <
              readout.remoteMeasurementTimeValue ∧
            readout.remoteMomentumValue = -readout.localMomentumValue ∧
              readout.momentumPredictionProbabilityValue = 1 ∧
                readout.remoteSubsystemNonDisturbanceAssumed = true

def PhysicalEPRDistributionalContinuumIdealizationAt
    (readout : PhysicalSourceRemoteCorrelationReadout) : Prop :=
  readout.source = .epr1935 ∧
    readout.derivation = .alternativePositionMomentumConditionalWavefunctions ∧
      readout.branch = .eprDistributionalContinuumIdealization ∧
        readout.model = physicalEprRemoteCorrelationModel ∧
          0 < readout.reducedPlanckConstantValue ∧
            readout.distributionalContinuumStateUsed = true ∧
              readout.idealContinuumStateSquareNormalizable = false ∧
                readout.finiteResolutionRegularizationSupplied = false

def PhysicalEPRNoncommutingAlternativeMeasurementsAt
    (readout : PhysicalSourceRemoteCorrelationReadout) : Prop :=
  readout.source = .epr1935 ∧
    readout.derivation = .alternativePositionMomentumConditionalWavefunctions ∧
      readout.branch = .eprNoncommutingAlternativeMeasurements ∧
        readout.model = physicalEprRemoteCorrelationModel ∧
          0 < readout.reducedPlanckConstantValue ∧
            readout.canonicalCommutatorMagnitudeValue =
                readout.reducedPlanckConstantValue ∧
              readout.positionConditionalStateIdentifier ≠
                  readout.momentumConditionalStateIdentifier ∧
                readout.distinctLocalProceduresAvailable = true ∧
                  readout.bothIncompatibleProceduresActuallyPerformed = false ∧
                    readout.commonRemotePhysicalSituationAssumed = true ∧
                      readout.commonRealityBridgeSupplied = true

def PhysicalEPRConditionalCompletenessObstructionAt
    (readout : PhysicalSourceRemoteCorrelationReadout) : Prop :=
  readout.source = .epr1935 ∧
    readout.derivation = .alternativePositionMomentumConditionalWavefunctions ∧
      readout.branch = .eprConditionalCompletenessObstruction ∧
        readout.model = physicalEprRemoteCorrelationModel ∧
          readout.realityCriterionOnlySufficient = true ∧
            readout.remoteSubsystemNonDisturbanceAssumed = true ∧
              readout.commonRemotePhysicalSituationAssumed = true ∧
                readout.commonRealityBridgeSupplied = true ∧
                  readout.jointWavefunctionRepresentationAvailable = false ∧
                    readout.wavefunctionCompletenessConditionApplied = true ∧
                      readout.completeReplacementTheoryConstructed = false

def PhysicalBellSingletSameSettingAnticorrelationAt
    (readout : PhysicalSourceRemoteCorrelationReadout) : Prop :=
  readout.source = .bell1964 ∧
    readout.derivation =
        .singletPredeterminationAndThreeSettingLocalityInequality ∧
      readout.branch = .bellSingletSameSettingAnticorrelation ∧
        readout.model = bellSingletRemoteCorrelationControlModel ∧
          readout.leftSpinOutcomeValue ^ 2 = 1 ∧
            readout.rightSameSettingSpinOutcomeValue =
                -readout.leftSpinOutcomeValue ∧
              readout.sameSettingCorrelationValue = -1 ∧
                readout.singletPreparationRetained = true ∧
                  readout.exactSameSettingAnticorrelationRetained = true

def PhysicalBellLocalResponseAndNormalizedDistributionAt
    (readout : PhysicalSourceRemoteCorrelationReadout) : Prop :=
  readout.source = .bell1964 ∧
    readout.derivation =
        .singletPredeterminationAndThreeSettingLocalityInequality ∧
      readout.branch = .bellLocalResponseAndNormalizedDistribution ∧
        readout.model = bellSingletRemoteCorrelationControlModel ∧
          0 < readout.hiddenVariableDensityValue ∧
            readout.normalizedHiddenVariableWeightValue = 1 ∧
              readout.leftSpinOutcomeValue ^ 2 = 1 ∧
                readout.rightSameSettingSpinOutcomeValue ^ 2 = 1 ∧
                  readout.settingLocalResponseAssumed = true ∧
                    readout.settingIndependentHiddenVariableDistributionAssumed =
                      true ∧
                      readout.sharedHiddenVariableDistributionNormalized = true

def PhysicalBellOriginalThreeSettingViolationAt
    (readout : PhysicalSourceRemoteCorrelationReadout) : Prop :=
  readout.source = .bell1964 ∧
    readout.derivation =
        .singletPredeterminationAndThreeSettingLocalityInequality ∧
      readout.branch = .bellOriginalThreeSettingViolation ∧
        readout.model = bellSingletRemoteCorrelationControlModel ∧
          readout.quantumCorrelationABValue =
              -readout.settingABDotProductValue ∧
            readout.quantumCorrelationACValue =
                -readout.settingACDotProductValue ∧
              readout.quantumCorrelationBCValue =
                  -readout.settingBCDotProductValue ∧
                readout.bellDifferenceMagnitudeValue =
                    |readout.quantumCorrelationABValue -
                      readout.quantumCorrelationACValue| ∧
                  readout.bellLocalUpperBoundValue =
                      1 + readout.quantumCorrelationBCValue ∧
                    readout.bellLocalUpperBoundValue <
                        readout.bellDifferenceMagnitudeValue ∧
                      readout.exactSameSettingAnticorrelationRetained = true ∧
                        readout.settingLocalResponseAssumed = true ∧
                          readout.settingIndependentHiddenVariableDistributionAssumed =
                            true

def PhysicalBellLocalIllustrationVersusExactQuantumCorrelationAt
    (readout : PhysicalSourceRemoteCorrelationReadout) : Prop :=
  readout.source = .bell1964 ∧
    readout.derivation =
        .singletPredeterminationAndThreeSettingLocalityInequality ∧
      readout.branch = .bellLocalIllustrationVersusExactQuantumCorrelation ∧
        readout.model = bellSingletRemoteCorrelationControlModel ∧
          0 < readout.selectedAngleFractionOfPiValue ∧
            readout.selectedAngleFractionOfPiValue < 1 ∧
              readout.localIllustrationCorrelationValue =
                  -1 + 2 * readout.selectedAngleFractionOfPiValue ∧
                readout.localIllustrationCorrelationValue ≠
                    readout.quantumCorrelationABValue ∧
                  readout.localIllustrationExactlyReproducesAllSingletAngles =
                    false

def PhysicalBellNonlocalCompletionAndQualifiedInfluenceAt
    (readout : PhysicalSourceRemoteCorrelationReadout) : Prop :=
  readout.source = .bell1964 ∧
    readout.derivation =
        .singletPredeterminationAndThreeSettingLocalityInequality ∧
      readout.branch = .bellNonlocalCompletionAndQualifiedInfluence ∧
        readout.model = bellSingletRemoteCorrelationControlModel ∧
          readout.nonlocalCompletionCanReproduceQuantumCorrelations = true ∧
            readout.allHiddenVariablesExcluded = false ∧
              readout.operationalSuperluminalSignallingDerived = false ∧
                readout.instantaneousInfluenceDerivedWithoutExtraDynamics =
                  false ∧
                  readout.fastSettingExperimentActuallyPerformed = false

noncomputable def physicalEprPositionPredictionReadout :
    PhysicalSourceRemoteCorrelationReadout where
  source := .epr1935
  derivation := .alternativePositionMomentumConditionalWavefunctions
  branch := .eprSeparatedPositionPrediction
  model := physicalEprRemoteCorrelationModel
  interactionBeginningValue := 0
  interactionEndingValue := 1
  remoteMeasurementTimeValue := 2
  localPositionValue := 3
  remotePositionValue := 5
  positionOffsetValue := 2
  localMomentumValue := 2
  remoteMomentumValue := -2
  reducedPlanckConstantValue := 1
  canonicalCommutatorMagnitudeValue := 1
  positionPredictionProbabilityValue := 1
  momentumPredictionProbabilityValue := 1
  positionConditionalStateIdentifier := 1
  momentumConditionalStateIdentifier := 2
  leftSpinOutcomeValue := 1
  rightSameSettingSpinOutcomeValue := -1
  normalizedHiddenVariableWeightValue := 1
  hiddenVariableDensityValue := 1
  settingABDotProductValue := 1 / 2
  settingACDotProductValue := -(1 / 2)
  settingBCDotProductValue := 1 / 2
  quantumCorrelationABValue := -(1 / 2)
  quantumCorrelationACValue := 1 / 2
  quantumCorrelationBCValue := -(1 / 2)
  sameSettingCorrelationValue := -1
  bellDifferenceMagnitudeValue := 1
  bellLocalUpperBoundValue := 1 / 2
  selectedAngleFractionOfPiValue := 1 / 3
  localIllustrationCorrelationValue := -(1 / 3)
  distributionalContinuumStateUsed := true
  idealContinuumStateSquareNormalizable := false
  finiteResolutionRegularizationSupplied := false
  interactionEndedBeforeMeasurement := true
  distinctLocalProceduresAvailable := true
  bothIncompatibleProceduresActuallyPerformed := false
  remoteSubsystemNonDisturbanceAssumed := true
  commonRemotePhysicalSituationAssumed := true
  realityCriterionOnlySufficient := true
  commonRealityBridgeSupplied := true
  jointWavefunctionRepresentationAvailable := false
  wavefunctionCompletenessConditionApplied := true
  completeReplacementTheoryConstructed := false
  singletPreparationRetained := true
  exactSameSettingAnticorrelationRetained := true
  settingLocalResponseAssumed := true
  settingIndependentHiddenVariableDistributionAssumed := true
  sharedHiddenVariableDistributionNormalized := true
  localIllustrationExactlyReproducesAllSingletAngles := false
  nonlocalCompletionCanReproduceQuantumCorrelations := true
  allHiddenVariablesExcluded := false
  operationalSuperluminalSignallingDerived := false
  instantaneousInfluenceDerivedWithoutExtraDynamics := false
  fastSettingExperimentActuallyPerformed := false

noncomputable def physicalEprMomentumPredictionReadout :=
  { physicalEprPositionPredictionReadout with
    branch := .eprSeparatedMomentumPrediction }

noncomputable def physicalEprDistributionalContinuumReadout :=
  { physicalEprPositionPredictionReadout with
    branch := .eprDistributionalContinuumIdealization }

noncomputable def physicalEprAlternativeMeasurementsReadout :=
  { physicalEprPositionPredictionReadout with
    branch := .eprNoncommutingAlternativeMeasurements }

noncomputable def physicalEprCompletenessReadout :=
  { physicalEprPositionPredictionReadout with
    branch := .eprConditionalCompletenessObstruction }

noncomputable def physicalBellSingletAnticorrelationReadout :=
  { physicalEprPositionPredictionReadout with
    source := .bell1964
    derivation := .singletPredeterminationAndThreeSettingLocalityInequality
    branch := .bellSingletSameSettingAnticorrelation
    model := bellSingletRemoteCorrelationControlModel }

noncomputable def physicalBellLocalResponseReadout :=
  { physicalBellSingletAnticorrelationReadout with
    branch := .bellLocalResponseAndNormalizedDistribution }

noncomputable def physicalBellOriginalInequalityReadout :=
  { physicalBellSingletAnticorrelationReadout with
    branch := .bellOriginalThreeSettingViolation }

noncomputable def physicalBellLocalIllustrationReadout :=
  { physicalBellSingletAnticorrelationReadout with
    branch := .bellLocalIllustrationVersusExactQuantumCorrelation }

noncomputable def physicalBellNonlocalCompletionReadout :=
  { physicalBellSingletAnticorrelationReadout with
    branch := .bellNonlocalCompletionAndQualifiedInfluence }

noncomputable def physicalEprInteractionNotEndedControl :=
  { physicalEprPositionPredictionReadout with
    interactionEndedBeforeMeasurement := false }

noncomputable def physicalEprPositionOffsetErasedControl :=
  { physicalEprPositionPredictionReadout with positionOffsetValue := 0 }

noncomputable def physicalEprNoDisturbanceErasedControl :=
  { physicalEprPositionPredictionReadout with
    remoteSubsystemNonDisturbanceAssumed := false }

noncomputable def physicalEprDistributionalStateErasedControl :=
  { physicalEprDistributionalContinuumReadout with
    distributionalContinuumStateUsed := false }

noncomputable def physicalEprContinuumStateDeclaredNormalizableControl :=
  { physicalEprDistributionalContinuumReadout with
    idealContinuumStateSquareNormalizable := true }

noncomputable def physicalEprFiniteResolutionRegularizationDeclaredDerivedControl :=
  { physicalEprDistributionalContinuumReadout with
    finiteResolutionRegularizationSupplied := true }

noncomputable def physicalEprMomentumSignReversedControl :=
  { physicalEprMomentumPredictionReadout with remoteMomentumValue := 2 }

noncomputable def physicalEprCommutatorErasedControl :=
  { physicalEprAlternativeMeasurementsReadout with
    canonicalCommutatorMagnitudeValue := 0 }

noncomputable def physicalEprDistinctConditionalStatesConflatedControl :=
  { physicalEprAlternativeMeasurementsReadout with
    momentumConditionalStateIdentifier := 1 }

noncomputable def physicalEprIncompatibleMeasurementsPerformedTogetherControl :=
  { physicalEprAlternativeMeasurementsReadout with
    bothIncompatibleProceduresActuallyPerformed := true }

noncomputable def physicalEprCommonRemoteSituationErasedControl :=
  { physicalEprCompletenessReadout with
    commonRemotePhysicalSituationAssumed := false }

noncomputable def physicalEprRealityCriterionPromotedToEquivalenceControl :=
  { physicalEprCompletenessReadout with
    realityCriterionOnlySufficient := false }

noncomputable def physicalEprReplacementTheoryDeclaredConstructedControl :=
  { physicalEprCompletenessReadout with
    completeReplacementTheoryConstructed := true }

noncomputable def physicalBellSingletAnticorrelationErasedControl :=
  { physicalBellSingletAnticorrelationReadout with
    rightSameSettingSpinOutcomeValue := 1 }

noncomputable def physicalBellHiddenDistributionUnnormalizedControl :=
  { physicalBellLocalResponseReadout with
    normalizedHiddenVariableWeightValue := 2 }

noncomputable def physicalBellSettingLocalityErasedControl :=
  { physicalBellLocalResponseReadout with
    settingLocalResponseAssumed := false }

noncomputable def physicalBellSettingIndependentDistributionErasedControl :=
  { physicalBellLocalResponseReadout with
    settingIndependentHiddenVariableDistributionAssumed := false }

noncomputable def physicalBellDotProductCorrelationSignChangedControl :=
  { physicalBellOriginalInequalityReadout with
    quantumCorrelationABValue := 1 / 2 }

noncomputable def physicalBellThreeSettingDifferenceErasedControl :=
  { physicalBellOriginalInequalityReadout with
    bellDifferenceMagnitudeValue := 0 }

noncomputable def physicalBellOriginalLocalBoundChangedControl :=
  { physicalBellOriginalInequalityReadout with
    bellLocalUpperBoundValue := 1 }

noncomputable def physicalBellLocalIllustrationPromotedToExactAgreementControl :=
  { physicalBellLocalIllustrationReadout with
    localIllustrationExactlyReproducesAllSingletAngles := true }

noncomputable def physicalBellAllHiddenVariablesDeclaredExcludedControl :=
  { physicalBellNonlocalCompletionReadout with allHiddenVariablesExcluded := true }

noncomputable def physicalBellOperationalSignallingClaimedControl :=
  { physicalBellNonlocalCompletionReadout with
    operationalSuperluminalSignallingDerived := true }

noncomputable def physicalBellInstantaneousInfluenceClaimedWithoutDynamicsControl :=
  { physicalBellNonlocalCompletionReadout with
    instantaneousInfluenceDerivedWithoutExtraDynamics := true }

noncomputable def physicalBellFastSettingExperimentDeclaredPerformedControl :=
  { physicalBellNonlocalCompletionReadout with
    fastSettingExperimentActuallyPerformed := true }

def physicalRemoteCorrelationPossibility :
    PossibilityStatusContext
      PhysicalRemoteCorrelationScopeClaim PhysicalRemoteCorrelationSource where
  consideredPossibleAt
    | .eprCompletedReplacementTheory, .epr1935 => True
    | .bellNonlocalHiddenVariableCompletionPossible, .bell1964 => True
    | .proposedFastSettingTestCanBePerformed, .bell1964 => True
    | _, _ => False

def physicalRemoteCorrelationEstablishment :
    EstablishmentStatusContext
      PhysicalRemoteCorrelationScopeClaim PhysicalRemoteCorrelationSource where
  establishedAt
    | .eprProcedureRelativePositionReality, .epr1935 => True
    | .eprProcedureRelativeMomentumReality, .epr1935 => True
    | .eprConditionalWavefunctionIncompleteness, .epr1935 => True
    | .bellLocalSingletCompletionExcluded, .bell1964 => True
    | .bellNonlocalHiddenVariableCompletionPossible, .bell1964 => True
    | _, _ => False

theorem physical_epr_position_and_momentum_predictions_have_distinct_source_values :
    PhysicalEPRSeparatedPositionPredictionAt physicalEprPositionPredictionReadout ∧
      PhysicalEPRSeparatedMomentumPredictionAt
          physicalEprMomentumPredictionReadout ∧
        physicalEprPositionPredictionReadout.remotePositionValue = 5 ∧
          physicalEprMomentumPredictionReadout.remoteMomentumValue = -2 := by
  norm_num [PhysicalEPRSeparatedPositionPredictionAt,
    PhysicalEPRSeparatedMomentumPredictionAt,
    physicalEprPositionPredictionReadout, physicalEprMomentumPredictionReadout]

theorem physical_epr_ideal_continuum_prediction_retains_distributional_state_scope :
    PhysicalEPRDistributionalContinuumIdealizationAt
        physicalEprDistributionalContinuumReadout ∧
      physicalEprDistributionalContinuumReadout.idealContinuumStateSquareNormalizable =
          false ∧
        physicalEprDistributionalContinuumReadout.finiteResolutionRegularizationSupplied =
          false := by
  norm_num [PhysicalEPRDistributionalContinuumIdealizationAt,
    physicalEprDistributionalContinuumReadout,
    physicalEprPositionPredictionReadout]

theorem physical_epr_incompatible_predictions_are_counterfactual_not_joint_measurements :
    PhysicalEPRNoncommutingAlternativeMeasurementsAt
        physicalEprAlternativeMeasurementsReadout ∧
      physicalEprAlternativeMeasurementsReadout.bothIncompatibleProceduresActuallyPerformed =
        false := by
  norm_num [PhysicalEPRNoncommutingAlternativeMeasurementsAt,
    physicalEprAlternativeMeasurementsReadout,
    physicalEprPositionPredictionReadout]

theorem physical_epr_incompleteness_does_not_construct_a_replacement_theory :
    PhysicalEPRConditionalCompletenessObstructionAt physicalEprCompletenessReadout ∧
      physicalEprCompletenessReadout.completeReplacementTheoryConstructed =
        false := by
  norm_num [PhysicalEPRConditionalCompletenessObstructionAt,
    physicalEprCompletenessReadout, physicalEprPositionPredictionReadout]

theorem physical_bell_singlet_anticorrelation_and_local_distribution_are_distinct :
    PhysicalBellSingletSameSettingAnticorrelationAt
        physicalBellSingletAnticorrelationReadout ∧
      PhysicalBellLocalResponseAndNormalizedDistributionAt
          physicalBellLocalResponseReadout := by
  norm_num [PhysicalBellSingletSameSettingAnticorrelationAt,
    PhysicalBellLocalResponseAndNormalizedDistributionAt,
    physicalBellSingletAnticorrelationReadout,
    physicalBellLocalResponseReadout, physicalEprPositionPredictionReadout]

theorem physical_bell_original_three_setting_inequality_has_a_strict_quantum_violation :
    PhysicalBellOriginalThreeSettingViolationAt
        physicalBellOriginalInequalityReadout ∧
      physicalBellOriginalInequalityReadout.bellDifferenceMagnitudeValue = 1 ∧
        physicalBellOriginalInequalityReadout.bellLocalUpperBoundValue =
          1 / 2 := by
  norm_num [PhysicalBellOriginalThreeSettingViolationAt,
    physicalBellOriginalInequalityReadout,
    physicalBellSingletAnticorrelationReadout,
    physicalEprPositionPredictionReadout, abs_of_neg]
  rfl

theorem physical_bell_local_illustration_preserves_anticorrelation_without_exact_agreement :
    PhysicalBellLocalIllustrationVersusExactQuantumCorrelationAt
        physicalBellLocalIllustrationReadout ∧
      physicalBellLocalIllustrationReadout.localIllustrationCorrelationValue =
        -(1 / 3 : Real) := by
  norm_num [PhysicalBellLocalIllustrationVersusExactQuantumCorrelationAt,
    physicalBellLocalIllustrationReadout,
    physicalBellSingletAnticorrelationReadout,
    physicalEprPositionPredictionReadout]

theorem physical_bell_nonlocal_completion_does_not_imply_operational_signalling :
    PhysicalBellNonlocalCompletionAndQualifiedInfluenceAt
        physicalBellNonlocalCompletionReadout ∧
      physicalBellNonlocalCompletionReadout.allHiddenVariablesExcluded = false ∧
        physicalBellNonlocalCompletionReadout.operationalSuperluminalSignallingDerived =
          false := by
  norm_num [PhysicalBellNonlocalCompletionAndQualifiedInfluenceAt,
    physicalBellNonlocalCompletionReadout,
    physicalBellSingletAnticorrelationReadout,
    physicalEprPositionPredictionReadout]

theorem epr_position_offset_postinteraction_separation_and_nondisturbance_are_independent :
    PhysicalEPRSeparatedPositionPredictionAt physicalEprPositionPredictionReadout ∧
      ¬PhysicalEPRSeparatedPositionPredictionAt
          physicalEprInteractionNotEndedControl ∧
        ¬PhysicalEPRSeparatedPositionPredictionAt
            physicalEprPositionOffsetErasedControl ∧
          ¬PhysicalEPRSeparatedPositionPredictionAt
              physicalEprNoDisturbanceErasedControl := by
  norm_num [PhysicalEPRSeparatedPositionPredictionAt,
    physicalEprInteractionNotEndedControl, physicalEprPositionOffsetErasedControl,
    physicalEprNoDisturbanceErasedControl, physicalEprPositionPredictionReadout]

theorem epr_distributional_state_normalizability_and_finite_resolution_scope_are_independent :
    PhysicalEPRDistributionalContinuumIdealizationAt
        physicalEprDistributionalContinuumReadout ∧
      ¬PhysicalEPRDistributionalContinuumIdealizationAt
          physicalEprDistributionalStateErasedControl ∧
        ¬PhysicalEPRDistributionalContinuumIdealizationAt
            physicalEprContinuumStateDeclaredNormalizableControl ∧
          ¬PhysicalEPRDistributionalContinuumIdealizationAt
              physicalEprFiniteResolutionRegularizationDeclaredDerivedControl := by
  norm_num [PhysicalEPRDistributionalContinuumIdealizationAt,
    physicalEprDistributionalStateErasedControl,
    physicalEprContinuumStateDeclaredNormalizableControl,
    physicalEprFiniteResolutionRegularizationDeclaredDerivedControl,
    physicalEprDistributionalContinuumReadout,
    physicalEprPositionPredictionReadout]

theorem epr_momentum_sign_commutator_and_counterfactual_procedures_are_independent :
    PhysicalEPRSeparatedMomentumPredictionAt physicalEprMomentumPredictionReadout ∧
      ¬PhysicalEPRSeparatedMomentumPredictionAt
          physicalEprMomentumSignReversedControl ∧
        PhysicalEPRNoncommutingAlternativeMeasurementsAt
            physicalEprAlternativeMeasurementsReadout ∧
          ¬PhysicalEPRNoncommutingAlternativeMeasurementsAt
              physicalEprCommutatorErasedControl ∧
            ¬PhysicalEPRNoncommutingAlternativeMeasurementsAt
                physicalEprDistinctConditionalStatesConflatedControl ∧
              ¬PhysicalEPRNoncommutingAlternativeMeasurementsAt
                  physicalEprIncompatibleMeasurementsPerformedTogetherControl := by
  norm_num [PhysicalEPRSeparatedMomentumPredictionAt,
    PhysicalEPRNoncommutingAlternativeMeasurementsAt,
    physicalEprMomentumPredictionReadout,
    physicalEprMomentumSignReversedControl,
    physicalEprAlternativeMeasurementsReadout,
    physicalEprCommutatorErasedControl,
    physicalEprDistinctConditionalStatesConflatedControl,
    physicalEprIncompatibleMeasurementsPerformedTogetherControl,
    physicalEprPositionPredictionReadout]

theorem epr_common_reality_sufficient_criterion_and_unconstructed_completion_are_independent :
    PhysicalEPRConditionalCompletenessObstructionAt physicalEprCompletenessReadout ∧
      ¬PhysicalEPRConditionalCompletenessObstructionAt
          physicalEprCommonRemoteSituationErasedControl ∧
        ¬PhysicalEPRConditionalCompletenessObstructionAt
            physicalEprRealityCriterionPromotedToEquivalenceControl ∧
          ¬PhysicalEPRConditionalCompletenessObstructionAt
              physicalEprReplacementTheoryDeclaredConstructedControl := by
  norm_num [PhysicalEPRConditionalCompletenessObstructionAt,
    physicalEprCommonRemoteSituationErasedControl,
    physicalEprRealityCriterionPromotedToEquivalenceControl,
    physicalEprReplacementTheoryDeclaredConstructedControl,
    physicalEprCompletenessReadout, physicalEprPositionPredictionReadout]

theorem bell_same_axis_anticorrelation_hidden_normalization_and_locality_are_independent :
    PhysicalBellSingletSameSettingAnticorrelationAt
        physicalBellSingletAnticorrelationReadout ∧
      ¬PhysicalBellSingletSameSettingAnticorrelationAt
          physicalBellSingletAnticorrelationErasedControl ∧
        PhysicalBellLocalResponseAndNormalizedDistributionAt
            physicalBellLocalResponseReadout ∧
          ¬PhysicalBellLocalResponseAndNormalizedDistributionAt
              physicalBellHiddenDistributionUnnormalizedControl ∧
            ¬PhysicalBellLocalResponseAndNormalizedDistributionAt
                physicalBellSettingLocalityErasedControl ∧
              ¬PhysicalBellLocalResponseAndNormalizedDistributionAt
                  physicalBellSettingIndependentDistributionErasedControl := by
  norm_num [PhysicalBellSingletSameSettingAnticorrelationAt,
    PhysicalBellLocalResponseAndNormalizedDistributionAt,
    physicalBellSingletAnticorrelationErasedControl,
    physicalBellHiddenDistributionUnnormalizedControl,
    physicalBellSettingLocalityErasedControl,
    physicalBellSettingIndependentDistributionErasedControl,
    physicalBellLocalResponseReadout,
    physicalBellSingletAnticorrelationReadout,
    physicalEprPositionPredictionReadout]

theorem bell_dot_product_three_setting_difference_and_original_local_bound_are_independent :
    PhysicalBellOriginalThreeSettingViolationAt
        physicalBellOriginalInequalityReadout ∧
      ¬PhysicalBellOriginalThreeSettingViolationAt
          physicalBellDotProductCorrelationSignChangedControl ∧
        ¬PhysicalBellOriginalThreeSettingViolationAt
            physicalBellThreeSettingDifferenceErasedControl ∧
          ¬PhysicalBellOriginalThreeSettingViolationAt
              physicalBellOriginalLocalBoundChangedControl := by
  norm_num [PhysicalBellOriginalThreeSettingViolationAt,
    physicalBellDotProductCorrelationSignChangedControl,
    physicalBellThreeSettingDifferenceErasedControl,
    physicalBellOriginalLocalBoundChangedControl,
    physicalBellOriginalInequalityReadout,
    physicalBellSingletAnticorrelationReadout,
    physicalEprPositionPredictionReadout, abs_of_neg]
  rfl

theorem bell_local_illustration_nonlocal_completion_and_signalling_scope_are_independent :
    PhysicalBellLocalIllustrationVersusExactQuantumCorrelationAt
        physicalBellLocalIllustrationReadout ∧
      ¬PhysicalBellLocalIllustrationVersusExactQuantumCorrelationAt
          physicalBellLocalIllustrationPromotedToExactAgreementControl ∧
        PhysicalBellNonlocalCompletionAndQualifiedInfluenceAt
            physicalBellNonlocalCompletionReadout ∧
          ¬PhysicalBellNonlocalCompletionAndQualifiedInfluenceAt
              physicalBellAllHiddenVariablesDeclaredExcludedControl ∧
            ¬PhysicalBellNonlocalCompletionAndQualifiedInfluenceAt
                physicalBellOperationalSignallingClaimedControl ∧
              ¬PhysicalBellNonlocalCompletionAndQualifiedInfluenceAt
                  physicalBellInstantaneousInfluenceClaimedWithoutDynamicsControl ∧
                ¬PhysicalBellNonlocalCompletionAndQualifiedInfluenceAt
                    physicalBellFastSettingExperimentDeclaredPerformedControl := by
  norm_num [PhysicalBellLocalIllustrationVersusExactQuantumCorrelationAt,
    PhysicalBellNonlocalCompletionAndQualifiedInfluenceAt,
    physicalBellLocalIllustrationReadout,
    physicalBellLocalIllustrationPromotedToExactAgreementControl,
    physicalBellNonlocalCompletionReadout,
    physicalBellAllHiddenVariablesDeclaredExcludedControl,
    physicalBellOperationalSignallingClaimedControl,
    physicalBellInstantaneousInfluenceClaimedWithoutDynamicsControl,
    physicalBellFastSettingExperimentDeclaredPerformedControl,
    physicalBellSingletAnticorrelationReadout,
    physicalEprPositionPredictionReadout]

theorem remote_correlation_source_overclaims_remain_epistemically_unestablished :
    ¬physicalRemoteCorrelationEstablishment.establishedAt
        .certaintyAloneSuppliesNoDisturbance .epr1935 ∧
      ¬physicalRemoteCorrelationEstablishment.establishedAt
          .distinctLocalMeasurementsActuallyPerformedTogether .epr1935 ∧
        ¬physicalRemoteCorrelationEstablishment.establishedAt
            .commonRemoteRealityFollowsWithoutSeparability .epr1935 ∧
          ¬physicalRemoteCorrelationEstablishment.establishedAt
              .bellAllHiddenVariableCompletionsExcluded .bell1964 ∧
            ¬physicalRemoteCorrelationEstablishment.establishedAt
                .bellInequalityViolationProvidesOperationalSignalling .bell1964 ∧
              ¬physicalRemoteCorrelationEstablishment.establishedAt
                  .distantDependenceAloneProvesInstantaneousInfluence .bell1964 ∧
                physicalRemoteCorrelationPossibility.TentativeAt
                  physicalRemoteCorrelationEstablishment
                    .eprCompletedReplacementTheory .epr1935 ∧
                  physicalRemoteCorrelationPossibility.TentativeAt
                    physicalRemoteCorrelationEstablishment
                      .proposedFastSettingTestCanBePerformed .bell1964 ∧
                    ¬physicalRemoteCorrelationEstablishment.establishedAt
                        .proposedFastSettingTestAlreadyPerformed .bell1964 ∧
                      ¬physicalRemoteCorrelationEstablishment.establishedAt
                          .eprIdealContinuumStateSquareNormalizable .epr1935 ∧
                        ¬physicalRemoteCorrelationEstablishment.establishedAt
                            .eprFiniteResolutionRegularizationDerived .epr1935 := by
  simp [physicalRemoteCorrelationPossibility,
    physicalRemoteCorrelationEstablishment,
    PossibilityStatusContext.TentativeAt]

theorem
    remote_correlation_sources_distinguish_epr_counterfactual_reality_bell_locality_inequality_and_scope :
    PhysicalEPRSeparatedPositionPredictionAt physicalEprPositionPredictionReadout ∧
      PhysicalEPRSeparatedMomentumPredictionAt
          physicalEprMomentumPredictionReadout ∧
        PhysicalEPRDistributionalContinuumIdealizationAt
            physicalEprDistributionalContinuumReadout ∧
          PhysicalEPRNoncommutingAlternativeMeasurementsAt
              physicalEprAlternativeMeasurementsReadout ∧
            PhysicalEPRConditionalCompletenessObstructionAt
                physicalEprCompletenessReadout ∧
              PhysicalBellSingletSameSettingAnticorrelationAt
                  physicalBellSingletAnticorrelationReadout ∧
                PhysicalBellLocalResponseAndNormalizedDistributionAt
                    physicalBellLocalResponseReadout ∧
                  PhysicalBellOriginalThreeSettingViolationAt
                      physicalBellOriginalInequalityReadout ∧
                    PhysicalBellLocalIllustrationVersusExactQuantumCorrelationAt
                        physicalBellLocalIllustrationReadout ∧
                      PhysicalBellNonlocalCompletionAndQualifiedInfluenceAt
                          physicalBellNonlocalCompletionReadout ∧
                        physicalEprPositionPredictionReadout.source ≠
                            physicalBellOriginalInequalityReadout.source ∧
                          ¬physicalRemoteCorrelationEstablishment.establishedAt
                              .bellAllHiddenVariableCompletionsExcluded .bell1964 := by
  refine ⟨physical_epr_position_and_momentum_predictions_have_distinct_source_values.1,
    physical_epr_position_and_momentum_predictions_have_distinct_source_values.2.1,
    physical_epr_ideal_continuum_prediction_retains_distributional_state_scope.1,
    physical_epr_incompatible_predictions_are_counterfactual_not_joint_measurements.1,
    physical_epr_incompleteness_does_not_construct_a_replacement_theory.1,
    physical_bell_singlet_anticorrelation_and_local_distribution_are_distinct.1,
    physical_bell_singlet_anticorrelation_and_local_distribution_are_distinct.2,
    physical_bell_original_three_setting_inequality_has_a_strict_quantum_violation.1,
    physical_bell_local_illustration_preserves_anticorrelation_without_exact_agreement.1,
    physical_bell_nonlocal_completion_does_not_imply_operational_signalling.1,
    ?_, remote_correlation_source_overclaims_remain_epistemically_unestablished.2.2.2.1⟩
  decide

end Countermodels

end RemoteCorrelationPredictionContext

end PhysicsLogic.Framework
