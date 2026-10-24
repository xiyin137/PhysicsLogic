import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ProtectedPredictionTransfer
import PhysicsLogic.Paradigm.ScaleAndRegime

/-!
# Protected Index Transport

Witten 1982 and Strominger-Vafa 1996 independently use the same narrow
technical inference.  An index-like observable is calculated in one regime,
the source and target regimes are admissibly connected, the observable is
protected along that connection, and an explicit transfer bridge carries the
calculated value to the target regime.

This module does not identify the Witten index with an elliptic genus, a BPS
degeneracy, or black-hole entropy.  It also does not define supersymmetry,
moduli spaces, D-branes, or state counting.  Those meanings and calculations
remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime
open PhysicsLogic.Paradigm.ProtectedPredictionTransfer

universe
  uDescription uSystem uRegime uObservable uValue uTheory uWorld uDerivation

/--
Proof-free data identifying one exact source-calculation and protected-
transport constraint. The source and target descriptions remain distinct
roles even when a paper selects the same description at both ends.
-/
structure ProtectedIndexTransportConstraint
    (Description : Type uDescription) (System : Type uSystem)
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Value : Type uValue) where
  sourceDescription : Description
  targetDescription : Description
  system : System
  sourceRegime : Regime
  targetRegime : Regime
  observable : Observable
  value : Value

/-!
The source-sensitive constraint pairs the repeated protected-transport route
with one typed paper-local derivation. It stores no proof of the source
calculation, protected connection, transfer calculation, or target prediction.
-/
structure ProtectedIndexTransportDerivationConstraint
    (Description : Type uDescription) (System : Type uSystem)
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Value : Type uValue) (Derivation : Type uDerivation) where
  transportConstraint :
    ProtectedIndexTransportConstraint
      Description System Regime Observable Value
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/--
The target phenomenon explained by protected transport: one indexed
observable has the selected value in one valid target description and regime.
-/
structure ProtectedTargetIndexPredictionPhenomenon
    (Description : Type uDescription) (System : Type uSystem)
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Value : Type uValue) where
  targetDescription : Description
  system : System
  targetRegime : Regime
  observable : Observable
  value : Value

/--
Proof-free data selected from one protected-index calculation. It retains all
seven selected objects and all nine relation families used by the shared
route. It stores no proof that either description is valid, that the source is
calculable, that the regimes are connected, or that the indexed value
transfers.
-/
structure ProtectedIndexCalculationModel
    (Description : Type uDescription) (System : Type uSystem)
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Value : Type uValue) where
  sourceDescription : Description
  targetDescription : Description
  system : System
  sourceRegime : Regime
  targetRegime : Regime
  observable : Observable
  value : Value
  validAt : Description -> Regime -> Prop
  observableIn : Observable -> Regime -> Prop
  predicts : Regime -> Observable -> Value -> Prop
  admissiblyConnected : Regime -> Regime -> Prop
  protectedAlong : Observable -> Regime -> Regime -> Prop
  describes : Description -> System -> Regime -> Prop
  sourceCalculable : Description -> System -> Regime -> Prop
  selectedTarget : Description -> System -> Regime -> Prop
  indexedObservableFor : System -> Observable -> Prop

namespace ProtectedIndexCalculationModel

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {Regime : Type uRegime}
  {Observable : Type uObservable}
  {Value : Type uValue}

/-- The exact protected-transport constraint selected by this model. -/
def selectedProtectedIndexTransportConstraint
    (model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value) :
    ProtectedIndexTransportConstraint
      Description System Regime Observable Value where
  sourceDescription := model.sourceDescription
  targetDescription := model.targetDescription
  system := model.system
  sourceRegime := model.sourceRegime
  targetRegime := model.targetRegime
  observable := model.observable
  value := model.value

def selectedProtectedIndexTransportDerivationConstraint
    (model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    ProtectedIndexTransportDerivationConstraint
      Description System Regime Observable Value Derivation where
  transportConstraint := model.selectedProtectedIndexTransportConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact situated target-index phenomenon selected by this model. -/
def selectedProtectedTargetIndexPredictionPhenomenon
    (model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value) :
    ProtectedTargetIndexPredictionPhenomenon
      Description System Regime Observable Value where
  targetDescription := model.targetDescription
  system := model.system
  targetRegime := model.targetRegime
  observable := model.observable
  value := model.value

/--
The complete inhabited protected-index transport route, stated directly at
one model instead of through the implication-valued transfer bridge.

The proposition keeps both valid descriptions, source calculability, target
selection, observable availability, the source prediction, admissible
connection, protection, and target prediction together at the same physical
indices. It does not identify Witten's index with Strominger-Vafa's elliptic
genus growth, and it does not require source and target regimes to be
definitionally distinct when a paper does not state that extra condition.
-/
def NonvacuousProtectedIndexTransportAt
    (model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value) : Prop :=
  model.validAt model.sourceDescription model.sourceRegime ∧
    model.validAt model.targetDescription model.targetRegime ∧
      model.describes
        model.sourceDescription model.system model.sourceRegime ∧
        model.describes
          model.targetDescription model.system model.targetRegime ∧
          model.sourceCalculable
            model.sourceDescription model.system model.sourceRegime ∧
            model.selectedTarget
              model.targetDescription model.system model.targetRegime ∧
              model.indexedObservableFor model.system model.observable ∧
                model.observableIn model.observable model.sourceRegime ∧
                  model.observableIn model.observable model.targetRegime ∧
                    model.predicts
                      model.sourceRegime model.observable model.value ∧
                      model.admissiblyConnected
                        model.sourceRegime model.targetRegime ∧
                        model.protectedAlong
                          model.observable model.sourceRegime
                            model.targetRegime ∧
                          model.predicts
                            model.targetRegime model.observable model.value

end ProtectedIndexCalculationModel

structure ProtectedIndexTheory
    (Theory : Type uTheory) (Description : Type uDescription)
    (System : Type uSystem) (Regime : Type uRegime)
    (Observable : Type uObservable) (Value : Type uValue) where
  theory : Theory
  model :
    ProtectedIndexCalculationModel
      Description System Regime Observable Value

structure ProtectedIndexWorld
    (World : Type uWorld) (Description : Type uDescription)
    (System : Type uSystem) (Regime : Type uRegime)
    (Observable : Type uObservable) (Value : Type uValue) where
  world : World
  model :
    ProtectedIndexCalculationModel
      Description System Regime Observable Value

inductive ProtectedIndexClaim where
  | selectedProtectedIndexSemantics
  | selectedSetup
  | sourceCalculation
  | admissibleConnection
  | protectedAlongConnection
  | transferBridge
  | routeApplicable
  | targetPrediction
  | establishedTransport
deriving DecidableEq, Repr

structure ProtectedIndexInterpretation
    (Theory : Type uTheory) (World : Type uWorld)
    (Description : Type uDescription) (System : Type uSystem)
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Value : Type uValue) where
  theoryUsesProtectedIndexModel :
    Theory →
      ProtectedIndexCalculationModel
        Description System Regime Observable Value → Prop
  protectedIndexModelRepresentsWorld :
    ProtectedIndexCalculationModel
        Description System Regime Observable Value →
      World → Prop
  theoryClaim :
    Theory →
      ProtectedIndexCalculationModel
        Description System Regime Observable Value →
      ProtectedIndexClaim → Prop
  physicalClaim :
    World →
      ProtectedIndexCalculationModel
        Description System Regime Observable Value →
      ProtectedIndexClaim → Prop

structure ProtectedIndexTransportContext
    (Description : Type uDescription) (System : Type uSystem)
    (Regime : Type uRegime) (Observable : Type uObservable)
    (Value : Type uValue) where
  selectedSourceDescription : Description
  selectedTargetDescription : Description
  selectedSystem : System
  selectedSourceRegime : Regime
  selectedTargetRegime : Regime
  selectedObservable : Observable
  selectedValue : Value
  validity : ValidityContext Description Regime
  prediction : ProtectedPredictionContext Regime Observable Value
  describes : Description → System → Regime → Prop
  sourceCalculable : Description → System → Regime → Prop
  selectedTarget : Description → System → Regime → Prop
  indexedObservableFor : System → Observable → Prop

namespace ProtectedIndexTransportContext

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {Regime : Type uRegime}
  {Observable : Type uObservable}
  {Value : Type uValue}
  (context :
    ProtectedIndexTransportContext
      Description System Regime Observable Value)

def calculationModelAt
    (sourceDescription targetDescription : Description)
    (system : System) (source target : Regime)
    (observable : Observable) (value : Value) :
    ProtectedIndexCalculationModel
      Description System Regime Observable Value :=
  {
    sourceDescription := sourceDescription
    targetDescription := targetDescription
    system := system
    sourceRegime := source
    targetRegime := target
    observable := observable
    value := value
    validAt := context.validity.validAt
    observableIn := context.prediction.observableIn
    predicts := context.prediction.predicts
    admissiblyConnected := context.prediction.admissiblyConnected
    protectedAlong := context.prediction.protectedAlong
    describes := context.describes
    sourceCalculable := context.sourceCalculable
    selectedTarget := context.selectedTarget
    indexedObservableFor := context.indexedObservableFor
  }

def modelAt
    (sourceDescription targetDescription : Description)
    (system : System) (source target : Regime)
    (observable : Observable) (value : Value) :
    ProtectedIndexCalculationModel
      Description System Regime Observable Value :=
  context.calculationModelAt sourceDescription targetDescription system
    source target observable value

def SelectedProtectedIndexSemanticsAt
    (model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value) : Prop :=
  model = context.calculationModelAt
    context.selectedSourceDescription context.selectedTargetDescription
      context.selectedSystem context.selectedSourceRegime
        context.selectedTargetRegime context.selectedObservable
          context.selectedValue

def calculationPredictionContextAt
    (_context :
      ProtectedIndexTransportContext
        Description System Regime Observable Value)
    (model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value) :
    ProtectedPredictionContext Regime Observable Value where
  observableIn := model.observableIn
  predicts := model.predicts
  admissiblyConnected := model.admissiblyConnected
  protectedAlong := model.protectedAlong

/-- Context-facing setup used by paper-local adapters. -/
def SelectedSetup : Prop :=
  context.validity.validAt
      context.selectedSourceDescription context.selectedSourceRegime ∧
    context.validity.validAt
        context.selectedTargetDescription context.selectedTargetRegime ∧
      context.describes context.selectedSourceDescription
          context.selectedSystem context.selectedSourceRegime ∧
        context.describes context.selectedTargetDescription
            context.selectedSystem context.selectedTargetRegime ∧
          context.sourceCalculable context.selectedSourceDescription
              context.selectedSystem context.selectedSourceRegime ∧
            context.selectedTarget context.selectedTargetDescription
                context.selectedSystem context.selectedTargetRegime ∧
              context.indexedObservableFor
                  context.selectedSystem context.selectedObservable ∧
                context.prediction.observableIn
                    context.selectedObservable context.selectedSourceRegime ∧
                  context.prediction.observableIn
                    context.selectedObservable context.selectedTargetRegime

def SetupDataAt
    (_context :
      ProtectedIndexTransportContext
        Description System Regime Observable Value)
    (model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value) : Prop :=
  model.validAt model.sourceDescription model.sourceRegime ∧
    model.validAt model.targetDescription model.targetRegime ∧
      model.describes
          model.sourceDescription model.system model.sourceRegime ∧
        model.describes
            model.targetDescription model.system model.targetRegime ∧
          model.sourceCalculable
              model.sourceDescription model.system model.sourceRegime ∧
            model.selectedTarget
                model.targetDescription model.system model.targetRegime ∧
              model.indexedObservableFor model.system model.observable ∧
                model.observableIn model.observable model.sourceRegime ∧
                  model.observableIn model.observable model.targetRegime

def SelectedSetupAt
    (model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value) : Prop :=
  context.SelectedProtectedIndexSemanticsAt model ∧
    context.SetupDataAt model

def SelectedSourceCalculation : Prop :=
  context.prediction.CalculationAt
    context.selectedSourceRegime context.selectedObservable
      context.selectedValue

def SourceCalculationAt
    (_context :
      ProtectedIndexTransportContext
        Description System Regime Observable Value)
    (model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value) : Prop :=
  (_context.calculationPredictionContextAt model).CalculationAt
    model.sourceRegime model.observable model.value

def SelectedProtectedConnection : Prop :=
  context.prediction.admissiblyConnected
      context.selectedSourceRegime context.selectedTargetRegime ∧
    context.prediction.protectedAlong context.selectedObservable
      context.selectedSourceRegime context.selectedTargetRegime

def ProtectedConnectionAt
    (_context :
      ProtectedIndexTransportContext
        Description System Regime Observable Value)
    (model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value) : Prop :=
  model.admissiblyConnected model.sourceRegime model.targetRegime ∧
    model.protectedAlong
      model.observable model.sourceRegime model.targetRegime

/--
The framework route needs only the transfer calculation at the selected
source, target, observable, and value.  A paper may prove this calculation by
establishing the stronger uniform `ProtectedTransferBridge`, but the shared
route does not store that universal rule as if it were an output.
-/
def TransferCalculation : Prop :=
  context.SelectedSourceCalculation →
    context.SelectedProtectedConnection →
      context.prediction.predicts
        context.selectedTargetRegime context.selectedObservable
          context.selectedValue

def TransferCalculationAt
    (_context :
      ProtectedIndexTransportContext
        Description System Regime Observable Value)
    (model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value) : Prop :=
  _context.SourceCalculationAt model →
    _context.ProtectedConnectionAt model →
      model.predicts model.targetRegime model.observable model.value

def ProtectedIndexRouteApplicableAt
    (model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value) : Prop :=
  context.SelectedSetupAt model ∧
    context.SourceCalculationAt model ∧
      context.ProtectedConnectionAt model ∧
        context.TransferCalculationAt model

/-- Exact model selection plus direct, inhabited source-to-target transport. -/
def EstablishedProtectedIndexPredictionAt
    (model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value) : Prop :=
  context.SelectedProtectedIndexSemanticsAt model ∧
    model.NonvacuousProtectedIndexTransportAt

/-!
The structural projection stops at the target indexed prediction. Witten's
spectral pairing and large-field asymptotics, and Strominger-Vafa's elliptic-
genus and weak/strong descriptions, remain paper-local realizations of the
same narrow source-calculation-plus-protection form.
-/
def toStructuralExplanationContext
    (model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value) :
    StructuralExplanationContext
      (ProtectedIndexCalculationModel
        Description System Regime Observable Value)
      (ProtectedIndexTransportConstraint
        Description System Regime Observable Value)
      (ProtectedTargetIndexPredictionPhenomenon
        Description System Regime Observable Value)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedProtectedIndexTransportConstraint ∧
        regime = model.targetRegime ∧
          context.ProtectedIndexRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon =
          model.selectedProtectedTargetIndexPredictionPhenomenon ∧
        regime = model.targetRegime ∧
          candidate.validAt
              candidate.targetDescription candidate.targetRegime ∧
            candidate.describes
                candidate.targetDescription candidate.system
                  candidate.targetRegime ∧
              candidate.selectedTarget
                  candidate.targetDescription candidate.system
                    candidate.targetRegime ∧
                candidate.indexedObservableFor
                    candidate.system candidate.observable ∧
                  candidate.observableIn
                      candidate.observable candidate.targetRegime ∧
                    candidate.predicts
                      candidate.targetRegime candidate.observable
                        candidate.value

/-- The complete selected route structurally explains its target prediction. -/
def DirectStructuralProtectedIndexTransportExplanationAt
    (model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains
    model model.selectedProtectedTargetIndexPredictionPhenomenon
      model.targetRegime

/-!
Source-sensitive explanation retains the same target-index phenomenon while
requiring one realized paper-local derivation in addition to the complete
shared route. Thus equal source and target values do not identify how the
protected quantity was defined, calculated, or transported.
-/
def toSourceSensitiveStructuralExplanationContext
    (context :
      ProtectedIndexTransportContext
        Description System Regime Observable Value)
    (model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (ProtectedIndexCalculationModel
        Description System Regime Observable Value)
      (ProtectedIndexTransportDerivationConstraint
        Description System Regime Observable Value Derivation)
      (ProtectedTargetIndexPredictionPhenomenon
        Description System Regime Observable Value)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedProtectedIndexTransportDerivationConstraint
            sourceDerivation derivationObtains ∧
        regime = model.targetRegime ∧
          derivationObtains sourceDerivation ∧
            context.ProtectedIndexRouteApplicableAt candidate
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

def DirectSourceStructuralProtectedIndexTransportExplanationAt
    (context :
      ProtectedIndexTransportContext
        Description System Regime Observable Value)
    (model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains).StructurallyExplains
    model model.selectedProtectedTargetIndexPredictionPhenomenon
      model.targetRegime

def protectedIndexTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value) :
    ProtectedIndexTheory
      Theory Description System Regime Observable Value :=
  ⟨theory, model⟩

def protectedIndexWorldAt
    {World : Type uWorld}
    (world : World)
    (model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value) :
    ProtectedIndexWorld
      World Description System Regime Observable Value :=
  ⟨world, model⟩

def ProtectedIndexClaimHoldsAt
    (model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value) :
    ProtectedIndexClaim → Prop
  | .selectedProtectedIndexSemantics =>
      context.SelectedProtectedIndexSemanticsAt model
  | .selectedSetup =>
      context.SelectedSetupAt model
  | .sourceCalculation =>
      context.SourceCalculationAt model
  | .admissibleConnection =>
      model.admissiblyConnected model.sourceRegime model.targetRegime
  | .protectedAlongConnection =>
      model.protectedAlong model.observable model.sourceRegime model.targetRegime
  | .transferBridge =>
      context.TransferCalculationAt model
  | .routeApplicable =>
      context.ProtectedIndexRouteApplicableAt model
  | .targetPrediction =>
      model.predicts model.targetRegime model.observable model.value
  | .establishedTransport =>
      context.EstablishedProtectedIndexPredictionAt model

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ProtectedIndexInterpretation
        Theory World Description System Regime Observable Value) :
    TheoryModelContext
      (ProtectedIndexWorld
        World Description System Regime Observable Value)
      (ProtectedIndexTheory
        Theory Description System Regime Observable Value)
      (ProtectedIndexCalculationModel
        Description System Regime Observable Value)
      ProtectedIndexClaim Unit where
  modelOf := fun model theoryUse =>
    model = theoryUse.model ∧
      context.SelectedSetupAt model ∧
        interpretation.theoryUsesProtectedIndexModel
          theoryUse.theory model
  represents := fun model representedWorld _ =>
    model = representedWorld.model ∧
      context.SelectedSetupAt model ∧
        interpretation.protectedIndexModelRepresentsWorld
          model representedWorld.world
  modelEntails := fun model claim _ =>
    context.SelectedProtectedIndexSemanticsAt model ∧
      context.ProtectedIndexClaimHoldsAt model claim
  theoryEntails := fun theoryUse claim _ =>
    interpretation.theoryUsesProtectedIndexModel
        theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim
        theoryUse.theory theoryUse.model claim
  trueIn := fun representedWorld claim _ =>
    interpretation.protectedIndexModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ProtectedIndexInterpretation
        Theory World Description System Regime Observable Value)
    (theory : Theory) (world : World)
    (model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value) : Prop :=
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      model (protectedIndexTheoryAt theory model) ()) ∧
    (context.toTheoryModelContext interpretation
    |>.ModelConclusionsAreWorldSound
      model (protectedIndexWorldAt world model) ())

def TheoryModelGroundedProtectedIndexPredictionAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ProtectedIndexInterpretation
        Theory World Description System Regime Observable Value)
    (theory : Theory) (world : World)
    (model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value) : Prop :=
  context.EstablishedProtectedIndexPredictionAt model ∧
    context.TheoryModelGroundingAt
      interpretation theory world model

theorem selected_semantics_and_setup_make_selected_setup_at
    {model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value}
    (selected : context.SelectedProtectedIndexSemanticsAt model)
    (setup : context.SelectedSetup) :
    context.SelectedSetupAt model := by
  refine ⟨selected, ?_⟩
  rw [selected]
  simpa [SetupDataAt, SelectedSetup, calculationModelAt] using setup

theorem setup_calculation_connection_and_bridge_make_route_applicable
    {model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value}
    (selected : context.SelectedProtectedIndexSemanticsAt model)
    (setup : context.SelectedSetup)
    (calculation : context.SelectedSourceCalculation)
    (connection : context.SelectedProtectedConnection)
    (bridge : context.TransferCalculation) :
    context.ProtectedIndexRouteApplicableAt model := by
  refine ⟨context.selected_semantics_and_setup_make_selected_setup_at
      selected setup, ?_, ?_, ?_⟩
  · rw [selected]
    simpa [SourceCalculationAt, SelectedSourceCalculation,
      calculationPredictionContextAt, calculationModelAt] using calculation
  · rw [selected]
    simpa [ProtectedConnectionAt, SelectedProtectedConnection,
      calculationModelAt] using connection
  · rw [selected]
    simpa [TransferCalculationAt, TransferCalculation,
      calculationPredictionContextAt, calculationModelAt] using bridge

theorem applicable_route_establishes_protected_target_prediction
    {model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value}
    (route :
      context.ProtectedIndexRouteApplicableAt model) :
    context.EstablishedProtectedIndexPredictionAt model := by
  rcases route with
    ⟨⟨selected, sourceValid, targetValid, sourceDescription,
        targetDescription, sourceCalculable, targetSelected,
        indexedObservable, sourceObservable, targetObservable⟩,
      sourceCalculation, connection, transfer⟩
  exact
    ⟨selected, sourceValid, targetValid, sourceDescription,
      targetDescription, sourceCalculable, targetSelected,
      indexedObservable, sourceObservable, targetObservable,
      sourceCalculation.2, connection.1, connection.2,
      transfer sourceCalculation connection⟩

/--
The source calculation, admissible protected connection, and pointwise
transfer calculation form a satisfied constraint that necessitates the fully
situated target indexed prediction.
-/
theorem applicable_route_realizes_structural_protected_index_transport_explanation
    {model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value}
    (route : context.ProtectedIndexRouteApplicableAt model) :
    context.DirectStructuralProtectedIndexTransportExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedProtectedIndexTransportConstraint
        model.selectedProtectedTargetIndexPredictionPhenomenon
          model.targetRegime
  · exact ⟨rfl, rfl, rfl, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
    have established :=
      context.applicable_route_establishes_protected_target_prediction
        candidateRoute
    rcases established.2 with
      ⟨_sourceValid, targetValid, _sourceDescription, targetDescription,
        _sourceCalculable, targetSelected, indexedObservable,
        _sourceObservable, targetObservable, _sourcePrediction, _connected,
        _protected, targetPrediction⟩
    exact
      ⟨rfl, rfl, rfl, targetValid, targetDescription, targetSelected,
        indexedObservable, targetObservable, targetPrediction⟩

theorem
    source_derivation_and_applicable_route_realize_source_structural_protected_index_transport_explanation
    {model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.ProtectedIndexRouteApplicableAt model) :
    context.DirectSourceStructuralProtectedIndexTransportExplanationAt
      model sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      model sourceDerivation derivationObtains)
    model
      (model.selectedProtectedIndexTransportDerivationConstraint
        sourceDerivation derivationObtains)
      model.selectedProtectedTargetIndexPredictionPhenomenon
        model.targetRegime
  · exact ⟨rfl, rfl, rfl, sourceRealized, route⟩
  · intro candidate satisfies
    rcases satisfies with
      ⟨rfl, _constraint, _regime, _source, candidateRoute⟩
    have established :=
      context.applicable_route_establishes_protected_target_prediction
        candidateRoute
    rcases established.2 with
      ⟨_sourceValid, targetValid, _sourceDescription, targetDescription,
        _sourceCalculable, targetSelected, indexedObservable,
        _sourceObservable, targetObservable, _sourcePrediction, _connected,
        _protected, targetPrediction⟩
    exact
      ⟨rfl, rfl, rfl, targetValid, targetDescription, targetSelected,
        indexedObservable, targetObservable, targetPrediction⟩

theorem
    source_structural_protected_index_explanation_exposes_derivation
    {model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralProtectedIndexTransportExplanationAt
        model sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

theorem
    source_structural_protected_index_explanation_entails_ordinary_explanation
    {model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralProtectedIndexTransportExplanationAt
        model sourceDerivation derivationObtains) :
    context.DirectStructuralProtectedIndexTransportExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_protected_index_transport_explanation
        satisfied.2.2.2.2

/-- Structural explanation exposes the complete situated target phenomenon. -/
theorem structural_protected_index_explanation_exposes_target_prediction
    {model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value}
    (explanation :
      context.DirectStructuralProtectedIndexTransportExplanationAt model) :
    model.validAt model.targetDescription model.targetRegime ∧
      model.describes
          model.targetDescription model.system model.targetRegime ∧
        model.selectedTarget
            model.targetDescription model.system model.targetRegime ∧
          model.indexedObservableFor model.system model.observable ∧
            model.observableIn model.observable model.targetRegime ∧
              model.predicts
                model.targetRegime model.observable model.value := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedProtectedTargetIndexPredictionPhenomenon
          model.targetRegime explanation
  exact obtains.2.2.2

/-- The established endpoint is exact selection plus direct transport facts. -/
theorem established_transport_iff_selected_and_nonvacuous
    {model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value} :
    context.EstablishedProtectedIndexPredictionAt model ↔
      context.SelectedProtectedIndexSemanticsAt model ∧
        model.NonvacuousProtectedIndexTransportAt :=
  Iff.rfl

theorem established_transport_exposes_selected_semantics
    {model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value}
    (established : context.EstablishedProtectedIndexPredictionAt model) :
    context.SelectedProtectedIndexSemanticsAt model :=
  established.1

/-- Direct transport facts reconstruct the selected pointwise calculation. -/
theorem established_transport_exposes_complete_route
    {model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value}
    (established : context.EstablishedProtectedIndexPredictionAt model) :
    context.ProtectedIndexRouteApplicableAt model := by
  rcases established with
    ⟨selected, sourceValid, targetValid, sourceDescription,
      targetDescription, sourceCalculable, targetSelected,
      indexedObservable, sourceObservable, targetObservable,
      sourcePrediction, connected, protection, targetPrediction⟩
  exact
    ⟨⟨selected, sourceValid, targetValid, sourceDescription,
        targetDescription, sourceCalculable, targetSelected,
        indexedObservable, sourceObservable, targetObservable⟩,
      ⟨sourceObservable, sourcePrediction⟩,
      ⟨connected, protection⟩,
      fun _sourceCalculation _connection => targetPrediction⟩

/-- The output-led endpoint reconstructs the same structural explanation. -/
theorem established_transport_realizes_structural_protected_index_explanation
    {model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value}
    (established : context.EstablishedProtectedIndexPredictionAt model) :
    context.DirectStructuralProtectedIndexTransportExplanationAt model :=
  context
    |>.applicable_route_realizes_structural_protected_index_transport_explanation
      (context.established_transport_exposes_complete_route established)

theorem established_transport_exposes_complete_setup
    {model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value}
    (established : context.EstablishedProtectedIndexPredictionAt model) :
    context.SelectedSetupAt model :=
  (context.established_transport_exposes_complete_route established).1

theorem established_transport_exposes_source_calculation
    {model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value}
    (established : context.EstablishedProtectedIndexPredictionAt model) :
    context.SourceCalculationAt model :=
  (context.established_transport_exposes_complete_route established).2.1

theorem established_transport_exposes_connection_and_protection
    {model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value}
    (established : context.EstablishedProtectedIndexPredictionAt model) :
    context.ProtectedConnectionAt model :=
  (context.established_transport_exposes_complete_route established).2.2.1

theorem established_transport_exposes_transfer_calculation
    {model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value}
    (established : context.EstablishedProtectedIndexPredictionAt model) :
    context.TransferCalculationAt model :=
  (context.established_transport_exposes_complete_route established).2.2.2

theorem established_transport_exposes_target_prediction
    {model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value}
    (established : context.EstablishedProtectedIndexPredictionAt model) :
    model.predicts model.targetRegime model.observable model.value :=
  by
    rcases established.2 with
      ⟨_sourceValid, _targetValid, _sourceDescription,
        _targetDescription, _sourceCalculable, _targetSelected,
        _indexedObservable, _sourceObservable, _targetObservable,
        _sourcePrediction, _connected, _protected, targetPrediction⟩
    exact targetPrediction

/--
An established shared transport exposes one direct inhabited protected-index
model. The transfer bridge has already been consumed, so the actual source
and target predictions now hold together with every route-used setup,
connection, and protection relation at one selected physical situation.
-/
theorem
    established_transport_exhibits_nonvacuous_protected_index_transport
    {model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value}
    (established : context.EstablishedProtectedIndexPredictionAt model) :
    model.NonvacuousProtectedIndexTransportAt :=
  established.2

theorem established_transport_realizes_every_shared_claim
    {model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value}
    (established : context.EstablishedProtectedIndexPredictionAt model) :
    ∀ claim, context.ProtectedIndexClaimHoldsAt model claim := by
  intro claim
  have route :=
    context.established_transport_exposes_complete_route established
  cases claim with
  | selectedProtectedIndexSemantics => exact established.1
  | selectedSetup => exact route.1
  | sourceCalculation => exact route.2.1
  | admissibleConnection => exact route.2.2.1.1
  | protectedAlongConnection => exact route.2.2.1.2
  | transferBridge => exact route.2.2.2
  | routeApplicable => exact route
  | targetPrediction =>
      exact context.established_transport_exposes_target_prediction established
  | establishedTransport => exact established

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation :
      ProtectedIndexInterpretation
        Theory World Description System Regime Observable Value)
    {theory : Theory} {world : World}
    {model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value}
    (setup : context.SelectedSetupAt model)
    (theoryUse :
      interpretation.theoryUsesProtectedIndexModel theory model)
    (worldRepresentation :
      interpretation.protectedIndexModelRepresentsWorld model world)
    (theoryTransfer :
      ∀ claim, context.ProtectedIndexClaimHoldsAt model claim ->
        interpretation.theoryClaim theory model claim)
    (worldTransfer :
      ∀ claim, context.ProtectedIndexClaimHoldsAt model claim ->
        interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt
      interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (protectedIndexTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (protectedIndexWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, setup, theoryUse⟩
    · intro claim modelConclusion
      exact ⟨theoryUse, theoryTransfer claim modelConclusion.2⟩
  · constructor
    · exact ⟨rfl, setup, worldRepresentation⟩
    · intro claim modelConclusion
      exact ⟨worldRepresentation, worldTransfer claim modelConclusion.2⟩

theorem theory_model_grounding_exposes_selected_setup
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      ProtectedIndexInterpretation
        Theory World Description System Regime Observable Value}
    {theory : Theory} {world : World}
    {model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value}
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.SelectedSetupAt model :=
  grounding.1.1.2.1

theorem established_transport_and_grounding_establish_grounded_transport
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      ProtectedIndexInterpretation
        Theory World Description System Regime Observable Value}
    {theory : Theory} {world : World}
    {model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value}
    (established : context.EstablishedProtectedIndexPredictionAt model)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world model) :
    context.TheoryModelGroundedProtectedIndexPredictionAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_transport_exposes_complete_technical_route
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      ProtectedIndexInterpretation
        Theory World Description System Regime Observable Value}
    {theory : Theory} {world : World}
    {model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value}
    (grounded :
      context.TheoryModelGroundedProtectedIndexPredictionAt
        interpretation theory world model) :
    context.ProtectedIndexRouteApplicableAt model :=
  context.established_transport_exposes_complete_route grounded.1

theorem grounded_transport_exposes_theory_and_world_bridges
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      ProtectedIndexInterpretation
        Theory World Description System Regime Observable Value}
    {theory : Theory} {world : World}
    {model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value}
    (grounded :
      context.TheoryModelGroundedProtectedIndexPredictionAt
        interpretation theory world model) :
    context.TheoryModelGroundingAt
      interpretation theory world model :=
  grounded.2

theorem grounded_transport_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation :
      ProtectedIndexInterpretation
        Theory World Description System Regime Observable Value}
    {theory : Theory} {world : World}
    {model :
      ProtectedIndexCalculationModel
        Description System Regime Observable Value}
    (grounded :
      context.TheoryModelGroundedProtectedIndexPredictionAt
        interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (protectedIndexTheoryAt theory model) claim ()) ∧
        (context.toTheoryModelContext interpretation
        |>.trueIn
          (protectedIndexWorldAt world model) claim ()) := by
  intro claim
  have claimConclusion :=
    context.established_transport_realizes_every_shared_claim
      grounded.1 claim
  have modelConclusion :
      context.toTheoryModelContext interpretation
        |>.modelEntails model claim () :=
    ⟨context.established_transport_exposes_selected_semantics grounded.1,
      claimConclusion⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        model (protectedIndexTheoryAt theory model)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        model (protectedIndexWorldAt world model)
        claim () modelConclusion grounded.2.2⟩

namespace Countermodels

inductive TestDescription where
  | source
  | target
deriving DecidableEq

inductive TestRegime where
  | source
  | target
deriving DecidableEq

def disconnectedCalculation :
    ProtectedIndexTransportContext
      TestDescription Unit TestRegime Unit Bool where
  selectedSourceDescription := .source
  selectedTargetDescription := .target
  selectedSystem := ()
  selectedSourceRegime := .source
  selectedTargetRegime := .target
  selectedObservable := ()
  selectedValue := false
  validity := { validAt := fun _ _ => True }
  prediction :=
    { observableIn := fun _ _ => True
      predicts := fun regime _ value =>
        match regime with
        | .source => value = false
        | .target => value = true
      admissiblyConnected := fun _ _ => False
      protectedAlong := fun _ _ _ => True }
  describes := fun _ _ _ => True
  sourceCalculable := fun _ _ _ => True
  selectedTarget := fun _ _ _ => True
  indexedObservableFor := fun _ _ => True

def disconnectedModel :
    ProtectedIndexCalculationModel
      TestDescription Unit TestRegime Unit Bool :=
  disconnectedCalculation.modelAt
    .source .target () .source .target () false

theorem source_calculation_without_connection_does_not_establish_transport :
    disconnectedCalculation.SelectedSetupAt disconnectedModel ∧
      disconnectedCalculation.SourceCalculationAt disconnectedModel ∧
      ¬disconnectedCalculation.ProtectedIndexRouteApplicableAt
        disconnectedModel := by
  refine ⟨?_, ?_, ?_⟩
  · simp [SelectedSetupAt, SelectedProtectedIndexSemanticsAt, SetupDataAt,
      disconnectedModel, modelAt, calculationModelAt,
      disconnectedCalculation]
  · simp [SourceCalculationAt, calculationPredictionContextAt,
      ProtectedPredictionContext.CalculationAt, disconnectedModel, modelAt,
      calculationModelAt, disconnectedCalculation]
  intro route
  exact route.2.2.1.1

def labelsWithoutTransfer :
    ProtectedIndexTransportContext
      TestDescription Unit TestRegime Unit Bool where
  selectedSourceDescription := .source
  selectedTargetDescription := .target
  selectedSystem := ()
  selectedSourceRegime := .source
  selectedTargetRegime := .target
  selectedObservable := ()
  selectedValue := false
  validity := { validAt := fun _ _ => True }
  prediction :=
    { observableIn := fun _ _ => True
      predicts := fun regime _ value =>
        match regime with
        | .source => value = false
        | .target => value = true
      admissiblyConnected := fun sourceRegime targetRegime =>
        sourceRegime = .source ∧ targetRegime = .target
      protectedAlong := fun _ _ _ => True }
  describes := fun _ _ _ => True
  sourceCalculable := fun _ _ _ => True
  selectedTarget := fun _ _ _ => True
  indexedObservableFor := fun _ _ => True

def labelsWithoutTransferModel :
    ProtectedIndexCalculationModel
      TestDescription Unit TestRegime Unit Bool :=
  labelsWithoutTransfer.modelAt
    .source .target () .source .target () false

theorem connection_and_protection_labels_do_not_supply_transfer_calculation :
    labelsWithoutTransfer.ProtectedConnectionAt labelsWithoutTransferModel ∧
      ¬labelsWithoutTransfer.TransferCalculationAt
        labelsWithoutTransferModel := by
  refine ⟨⟨⟨rfl, rfl⟩, trivial⟩, ?_⟩
  intro transfer
  have targetPrediction :=
    transfer ⟨trivial, rfl⟩ ⟨⟨rfl, rfl⟩, trivial⟩
  exact Bool.noConfusion targetPrediction

def vacuousBridgeWithoutSetup :
    ProtectedIndexTransportContext
      TestDescription Unit TestRegime Unit Bool where
  selectedSourceDescription := .source
  selectedTargetDescription := .target
  selectedSystem := ()
  selectedSourceRegime := .source
  selectedTargetRegime := .target
  selectedObservable := ()
  selectedValue := false
  validity := { validAt := fun _ _ => False }
  prediction :=
    { observableIn := fun _ _ => False
      predicts := fun _ _ _ => False
      admissiblyConnected := fun _ _ => False
      protectedAlong := fun _ _ _ => False }
  describes := fun _ _ _ => False
  sourceCalculable := fun _ _ _ => False
  selectedTarget := fun _ _ _ => False
  indexedObservableFor := fun _ _ => False

def vacuousBridgeModel :
    ProtectedIndexCalculationModel
      TestDescription Unit TestRegime Unit Bool :=
  vacuousBridgeWithoutSetup.modelAt
    .source .target () .source .target () false

theorem transfer_calculation_without_setup_is_not_applicable :
    vacuousBridgeWithoutSetup.TransferCalculationAt vacuousBridgeModel ∧
      ¬vacuousBridgeWithoutSetup.SelectedSetupAt vacuousBridgeModel ∧
      ¬vacuousBridgeWithoutSetup.ProtectedIndexRouteApplicableAt
        vacuousBridgeModel := by
  refine ⟨?_, ?_, ?_⟩
  · intro sourceCalculation _connection
    exact False.elim sourceCalculation.2
  · intro setup
    exact setup.2.1
  · intro route
    exact route.1.2.1

theorem
    transfer_calculation_without_setup_does_not_exhibit_nonvacuous_protected_index_transport :
    vacuousBridgeWithoutSetup.TransferCalculationAt vacuousBridgeModel ∧
      ¬vacuousBridgeModel.NonvacuousProtectedIndexTransportAt := by
  refine ⟨transfer_calculation_without_setup_is_not_applicable.1, ?_⟩
  simp [
    ProtectedIndexCalculationModel.NonvacuousProtectedIndexTransportAt,
    vacuousBridgeModel, vacuousBridgeWithoutSetup, modelAt,
    calculationModelAt]

theorem transfer_calculation_without_setup_is_not_established :
    vacuousBridgeWithoutSetup.TransferCalculationAt vacuousBridgeModel ∧
      ¬vacuousBridgeWithoutSetup.EstablishedProtectedIndexPredictionAt
        vacuousBridgeModel := by
  refine ⟨transfer_calculation_without_setup_is_not_applicable.1, ?_⟩
  simp [EstablishedProtectedIndexPredictionAt,
    ProtectedIndexCalculationModel.NonvacuousProtectedIndexTransportAt,
    vacuousBridgeModel, vacuousBridgeWithoutSetup, modelAt,
    calculationModelAt]

def targetPredictionWithoutTransport :
    ProtectedIndexTransportContext
      TestDescription Unit TestRegime Unit Bool where
  selectedSourceDescription := .source
  selectedTargetDescription := .target
  selectedSystem := ()
  selectedSourceRegime := .source
  selectedTargetRegime := .target
  selectedObservable := ()
  selectedValue := false
  validity := { validAt := fun _ _ => True }
  prediction :=
    { observableIn := fun _ _ => True
      predicts := fun regime _ value =>
        match regime with
        | .source => value = true
        | .target => value = false
      admissiblyConnected := fun _ _ => False
      protectedAlong := fun _ _ _ => True }
  describes := fun _ _ _ => True
  sourceCalculable := fun _ _ _ => True
  selectedTarget := fun _ _ _ => True
  indexedObservableFor := fun _ _ => True

def targetPredictionWithoutTransportModel :
    ProtectedIndexCalculationModel
      TestDescription Unit TestRegime Unit Bool :=
  targetPredictionWithoutTransport.modelAt
    .source .target () .source .target () false

theorem target_prediction_without_source_transport_is_not_established :
    targetPredictionWithoutTransportModel.predicts
        targetPredictionWithoutTransportModel.targetRegime
          targetPredictionWithoutTransportModel.observable
            targetPredictionWithoutTransportModel.value ∧
      ¬targetPredictionWithoutTransport.EstablishedProtectedIndexPredictionAt
        targetPredictionWithoutTransportModel := by
  simp [EstablishedProtectedIndexPredictionAt,
    ProtectedIndexCalculationModel.NonvacuousProtectedIndexTransportAt,
    targetPredictionWithoutTransportModel, targetPredictionWithoutTransport,
    modelAt, calculationModelAt]

/--
A correctly situated target prediction may obtain for an independent reason.
Without the source calculation and protected connection it is not explained by
the protected-index transport route.
-/
theorem target_prediction_without_transport_has_no_structural_explanation :
    (targetPredictionWithoutTransport.toStructuralExplanationContext
        targetPredictionWithoutTransportModel).phenomenonObtains
      targetPredictionWithoutTransportModel
      (targetPredictionWithoutTransportModel
        |>.selectedProtectedTargetIndexPredictionPhenomenon)
      targetPredictionWithoutTransportModel.targetRegime ∧
      ¬(targetPredictionWithoutTransport
        |>.DirectStructuralProtectedIndexTransportExplanationAt
          targetPredictionWithoutTransportModel) := by
  constructor
  · simp [toStructuralExplanationContext,
      ProtectedIndexCalculationModel.selectedProtectedTargetIndexPredictionPhenomenon,
      targetPredictionWithoutTransportModel,
      targetPredictionWithoutTransport, modelAt, calculationModelAt]
  · intro explanation
    rcases explanation with ⟨_constraint, satisfies, _necessitates⟩
    exact satisfies.2.2.2.2.2.1.1

inductive TestTheory where
  | selected

inductive TestWorld where
  | selected

def completedTransport :
    ProtectedIndexTransportContext
      TestDescription Unit TestRegime Unit Bool where
  selectedSourceDescription := .source
  selectedTargetDescription := .target
  selectedSystem := ()
  selectedSourceRegime := .source
  selectedTargetRegime := .target
  selectedObservable := ()
  selectedValue := true
  validity := { validAt := fun _ _ => True }
  prediction :=
    { observableIn := fun _ _ => True
      predicts := fun _ _ value => value = true
      admissiblyConnected := fun _ _ => True
      protectedAlong := fun _ _ _ => True }
  describes := fun _ _ _ => True
  sourceCalculable := fun _ _ _ => True
  selectedTarget := fun _ _ _ => True
  indexedObservableFor := fun _ _ => True

def completedTransportModel :
    ProtectedIndexCalculationModel
      TestDescription Unit TestRegime Unit Bool :=
  completedTransport.modelAt
    .source .target () .source .target () true

theorem completed_transport_result :
    completedTransport.EstablishedProtectedIndexPredictionAt
      completedTransportModel := by
  apply completedTransport.applicable_route_establishes_protected_target_prediction
  apply completedTransport.setup_calculation_connection_and_bridge_make_route_applicable
  · rfl
  · simp [SelectedSetup, completedTransport]
  · simp [SelectedSourceCalculation, ProtectedPredictionContext.CalculationAt,
      completedTransport]
  · exact ⟨trivial, trivial⟩
  intro sourceCalculation _connection
  exact sourceCalculation.2

theorem
    completed_transport_and_ordinary_explanation_without_source_derivation_have_no_source_explanation :
    completedTransport.EstablishedProtectedIndexPredictionAt
        completedTransportModel ∧
      completedTransport.DirectStructuralProtectedIndexTransportExplanationAt
          completedTransportModel ∧
        ¬completedTransport.DirectSourceStructuralProtectedIndexTransportExplanationAt
          completedTransportModel false
            (fun derivation : Bool => derivation = true) := by
  refine
    ⟨completed_transport_result,
      completedTransport
        |>.established_transport_realizes_structural_protected_index_explanation
          completed_transport_result,
      ?_⟩
  intro sourceExplanation
  have sourceRealized :=
    completedTransport
      |>.source_structural_protected_index_explanation_exposes_derivation
        sourceExplanation
  exact Bool.noConfusion sourceRealized

def theoryRejectsCompletedTransport :
    ProtectedIndexInterpretation
      TestTheory TestWorld TestDescription Unit TestRegime Unit Bool where
  theoryUsesProtectedIndexModel := fun _ _ => True
  protectedIndexModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim => claim ≠ .establishedTransport
  physicalClaim := fun _ _ _ => True

theorem completed_transport_does_not_supply_theory_model_grounding :
    completedTransport.EstablishedProtectedIndexPredictionAt
        completedTransportModel ∧
      ¬completedTransport.TheoryModelGroundingAt
        theoryRejectsCompletedTransport .selected .selected
          completedTransportModel := by
  refine ⟨completed_transport_result, ?_⟩
  intro grounding
  have selected :=
    completedTransport.established_transport_exposes_selected_semantics
      completed_transport_result
  have claimConclusion :=
    completedTransport.established_transport_realizes_every_shared_claim
      completed_transport_result .establishedTransport
  have transferred :=
    grounding.1.2 .establishedTransport
      ⟨selected, claimConclusion⟩
  exact transferred.2 rfl

def allClaimsDeclaredTrue :
    ProtectedIndexInterpretation
      TestTheory TestWorld TestDescription Unit TestRegime Unit Bool where
  theoryUsesProtectedIndexModel := fun _ _ => True
  protectedIndexModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def selectedSetupWithoutTransport :
    ProtectedIndexTransportContext
      TestDescription Unit TestRegime Unit Bool where
  selectedSourceDescription := .source
  selectedTargetDescription := .target
  selectedSystem := ()
  selectedSourceRegime := .source
  selectedTargetRegime := .target
  selectedObservable := ()
  selectedValue := false
  validity := { validAt := fun _ _ => True }
  prediction :=
    { observableIn := fun _ _ => True
      predicts := fun _ _ _ => False
      admissiblyConnected := fun _ _ => False
      protectedAlong := fun _ _ _ => False }
  describes := fun _ _ _ => True
  sourceCalculable := fun _ _ _ => True
  selectedTarget := fun _ _ _ => True
  indexedObservableFor := fun _ _ => True

def selectedSetupWithoutTransportModel :
    ProtectedIndexCalculationModel
      TestDescription Unit TestRegime Unit Bool :=
  selectedSetupWithoutTransport.modelAt
    .source .target () .source .target () false

theorem selected_setup_without_transport_is_groundable_setup :
    selectedSetupWithoutTransport.SelectedSetupAt
      selectedSetupWithoutTransportModel := by
  simp [SelectedSetupAt, SelectedProtectedIndexSemanticsAt, SetupDataAt,
    selectedSetupWithoutTransportModel, selectedSetupWithoutTransport,
    modelAt, calculationModelAt]

def declaredGroundingWithoutTransportRoute :
    selectedSetupWithoutTransport.TheoryModelGroundingAt
      allClaimsDeclaredTrue .selected .selected
        selectedSetupWithoutTransportModel := by
  apply selectedSetupWithoutTransport.theory_model_inputs_establish_grounding
    allClaimsDeclaredTrue
  · exact selected_setup_without_transport_is_groundable_setup
  · trivial
  · trivial
  · intro _claim _modelConclusion
    trivial
  · intro _claim _modelConclusion
    trivial

theorem theory_model_grounding_does_not_supply_transport_route :
    selectedSetupWithoutTransport.TheoryModelGroundingAt
        allClaimsDeclaredTrue .selected .selected
          selectedSetupWithoutTransportModel ∧
      ¬selectedSetupWithoutTransport.ProtectedIndexRouteApplicableAt
        selectedSetupWithoutTransportModel := by
  refine ⟨declaredGroundingWithoutTransportRoute, ?_⟩
  intro route
  exact route.2.1.2

theorem theory_and_world_claims_do_not_reconstruct_technical_route :
    let semantics :=
      selectedSetupWithoutTransport.toTheoryModelContext allClaimsDeclaredTrue
    semantics.theoryEntails
        (protectedIndexTheoryAt TestTheory.selected
          selectedSetupWithoutTransportModel)
        .establishedTransport () ∧
      semantics.trueIn
          (protectedIndexWorldAt TestWorld.selected
            selectedSetupWithoutTransportModel)
          .establishedTransport () ∧
        ¬selectedSetupWithoutTransport.ProtectedIndexRouteApplicableAt
          selectedSetupWithoutTransportModel := by
  exact
    ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩,
      fun route => route.2.1.2⟩

def directOutputsOnUnselectedModel :
    ProtectedIndexCalculationModel
      TestDescription Unit TestRegime Unit Bool :=
  { completedTransportModel with sourceDescription := .target }

theorem unselected_model_has_direct_protected_transport_outputs :
    directOutputsOnUnselectedModel.NonvacuousProtectedIndexTransportAt := by
  simp [ProtectedIndexCalculationModel.NonvacuousProtectedIndexTransportAt,
    directOutputsOnUnselectedModel, completedTransportModel,
    completedTransport, modelAt, calculationModelAt]

theorem direct_transport_outputs_without_selected_setup_cannot_ground :
    directOutputsOnUnselectedModel.NonvacuousProtectedIndexTransportAt ∧
      ¬completedTransport.SelectedSetupAt directOutputsOnUnselectedModel ∧
        ¬completedTransport.TheoryModelGroundingAt
          allClaimsDeclaredTrue .selected .selected
            directOutputsOnUnselectedModel := by
  have noSetup :
      ¬completedTransport.SelectedSetupAt directOutputsOnUnselectedModel := by
    intro setup
    exact TestDescription.noConfusion
      (congrArg ProtectedIndexCalculationModel.sourceDescription setup.1)
  refine ⟨unselected_model_has_direct_protected_transport_outputs,
    noSetup, ?_⟩
  intro grounding
  exact noSetup
    (completedTransport.theory_model_grounding_exposes_selected_setup
      grounding)

inductive PhysicalProtectedIndexSource where
  | witten1982
  | stromingerVafa1996
deriving DecidableEq, Repr

inductive PhysicalProtectedIndexedObservable where
  | periodicFiniteVolumeSupertrace
  | weightedEllipticGenusCardyGrowth
deriving DecidableEq, Repr

inductive PhysicalProtectedIndexSystem where
  | pureNOneSUN
  | typeIIOnK3TimesCircle
deriving DecidableEq, Repr

inductive PhysicalProtectedIndexRegime where
  | smallPeriodicSpatialThreeTorus
  | largePeriodicSpatialThreeTorus
  | weaklyCoupledDbraneBoundState
  | stronglyCoupledExtremalBlackHole
deriving DecidableEq, Repr

structure PhysicalProtectedIndexReadout where
  source : PhysicalProtectedIndexSource
  system : PhysicalProtectedIndexSystem
  observable : PhysicalProtectedIndexedObservable
  sourceRegime : PhysicalProtectedIndexRegime
  targetRegime : PhysicalProtectedIndexRegime
  sourceProtectedValue : Nat
  targetProtectedValue : Nat
  colors : Nat
  axionCharge : Nat
  electricChargeSquaredHalf : Nat
  symmetricProductCopyCount : Nat
  cardyCentralCharge : Nat
  regimesAdmissiblyConnected : Bool
  indexedObservableProtected : Bool
  sourceCalculationEstablished : Bool
  explicitTransportBridgeEstablished : Bool
  weightedRatherThanRawBPSCount : Bool
  actualBPSDegeneracyModuliIndependent : Bool
  leadingLargeChargeScopeRequired : Bool
  exactFiniteChargeEntropyEqualityEstablished : Bool
  infiniteVolumeVacuumIdentificationEstablished : Bool

def physicalWitten1982FiniteVolumeIndexTransport :
    PhysicalProtectedIndexReadout where
  source := .witten1982
  system := .pureNOneSUN
  observable := .periodicFiniteVolumeSupertrace
  sourceRegime := .smallPeriodicSpatialThreeTorus
  targetRegime := .largePeriodicSpatialThreeTorus
  sourceProtectedValue := 3
  targetProtectedValue := 3
  colors := 3
  axionCharge := 0
  electricChargeSquaredHalf := 0
  symmetricProductCopyCount := 0
  cardyCentralCharge := 0
  regimesAdmissiblyConnected := true
  indexedObservableProtected := true
  sourceCalculationEstablished := true
  explicitTransportBridgeEstablished := true
  weightedRatherThanRawBPSCount := false
  actualBPSDegeneracyModuliIndependent := false
  leadingLargeChargeScopeRequired := false
  exactFiniteChargeEntropyEqualityEstablished := false
  infiniteVolumeVacuumIdentificationEstablished := false

def physicalStromingerVafa1996EllipticGenusTransport :
    PhysicalProtectedIndexReadout where
  source := .stromingerVafa1996
  system := .typeIIOnK3TimesCircle
  observable := .weightedEllipticGenusCardyGrowth
  sourceRegime := .weaklyCoupledDbraneBoundState
  targetRegime := .stronglyCoupledExtremalBlackHole
  sourceProtectedValue := 5
  targetProtectedValue := 5
  colors := 0
  axionCharge := 9
  electricChargeSquaredHalf := 4
  symmetricProductCopyCount := 5
  cardyCentralCharge := 30
  regimesAdmissiblyConnected := true
  indexedObservableProtected := true
  sourceCalculationEstablished := true
  explicitTransportBridgeEstablished := true
  weightedRatherThanRawBPSCount := true
  actualBPSDegeneracyModuliIndependent := false
  leadingLargeChargeScopeRequired := true
  exactFiniteChargeEntropyEqualityEstablished := false
  infiniteVolumeVacuumIdentificationEstablished := false

def PhysicalWittenFiniteVolumeIndexTransportAt
    (readout : PhysicalProtectedIndexReadout) : Prop :=
  readout.source = .witten1982 ∧
    readout.system = .pureNOneSUN ∧
      readout.observable = .periodicFiniteVolumeSupertrace ∧
        readout.sourceRegime = .smallPeriodicSpatialThreeTorus ∧
          readout.targetRegime = .largePeriodicSpatialThreeTorus ∧
            readout.sourceProtectedValue = readout.colors ∧
              readout.targetProtectedValue =
                  readout.sourceProtectedValue ∧
                readout.regimesAdmissiblyConnected = true ∧
                  readout.indexedObservableProtected = true ∧
                    readout.sourceCalculationEstablished = true ∧
                      readout.explicitTransportBridgeEstablished = true ∧
                        readout.infiniteVolumeVacuumIdentificationEstablished =
                          false

def PhysicalStromingerVafaEllipticGenusTransportAt
    (readout : PhysicalProtectedIndexReadout) : Prop :=
  readout.source = .stromingerVafa1996 ∧
    readout.system = .typeIIOnK3TimesCircle ∧
      readout.observable = .weightedEllipticGenusCardyGrowth ∧
        readout.sourceRegime = .weaklyCoupledDbraneBoundState ∧
          readout.targetRegime = .stronglyCoupledExtremalBlackHole ∧
            readout.axionCharge > 1 ∧
              readout.electricChargeSquaredHalf > 1 ∧
                readout.symmetricProductCopyCount =
                    readout.electricChargeSquaredHalf + 1 ∧
                  readout.cardyCentralCharge =
                      6 * readout.symmetricProductCopyCount ∧
                    readout.sourceProtectedValue =
                        readout.symmetricProductCopyCount ∧
                      readout.targetProtectedValue =
                          readout.sourceProtectedValue ∧
                        readout.regimesAdmissiblyConnected = true ∧
                          readout.indexedObservableProtected = true ∧
                            readout.explicitTransportBridgeEstablished = true ∧
                              readout.weightedRatherThanRawBPSCount = true ∧
                                readout.actualBPSDegeneracyModuliIndependent =
                                    false ∧
                                  readout.leadingLargeChargeScopeRequired =
                                      true ∧
                                    readout.exactFiniteChargeEntropyEqualityEstablished =
                                      false

theorem physical_witten_finite_volume_index_transport_is_nonvacuous :
    PhysicalWittenFiniteVolumeIndexTransportAt
      physicalWitten1982FiniteVolumeIndexTransport := by
  simp [PhysicalWittenFiniteVolumeIndexTransportAt,
    physicalWitten1982FiniteVolumeIndexTransport]

theorem physical_strominger_vafa_elliptic_genus_transport_is_nonvacuous :
    PhysicalStromingerVafaEllipticGenusTransportAt
      physicalStromingerVafa1996EllipticGenusTransport := by
  simp [PhysicalStromingerVafaEllipticGenusTransportAt,
    physicalStromingerVafa1996EllipticGenusTransport]

def physicalWittenIndexTransportWithoutBridge :
    PhysicalProtectedIndexReadout :=
  { physicalWitten1982FiniteVolumeIndexTransport with
    explicitTransportBridgeEstablished := false }

def physicalWittenIndexTransportInfiniteVolumeOverclaim :
    PhysicalProtectedIndexReadout :=
  { physicalWitten1982FiniteVolumeIndexTransport with
    infiniteVolumeVacuumIdentificationEstablished := true }

def physicalStromingerVafaMissingSymmetricProductOffset :
    PhysicalProtectedIndexReadout :=
  { physicalStromingerVafa1996EllipticGenusTransport with
    symmetricProductCopyCount := 4 }

def physicalStromingerVafaRawDegeneracyOverclaim :
    PhysicalProtectedIndexReadout :=
  { physicalStromingerVafa1996EllipticGenusTransport with
    actualBPSDegeneracyModuliIndependent := true }

def physicalStromingerVafaExactFiniteChargeOverclaim :
    PhysicalProtectedIndexReadout :=
  { physicalStromingerVafa1996EllipticGenusTransport with
    exactFiniteChargeEntropyEqualityEstablished := true }

theorem physical_protected_indices_reject_missing_bridges_and_scope_overclaims :
    ¬PhysicalWittenFiniteVolumeIndexTransportAt
        physicalWittenIndexTransportWithoutBridge ∧
      ¬PhysicalWittenFiniteVolumeIndexTransportAt
        physicalWittenIndexTransportInfiniteVolumeOverclaim ∧
        ¬PhysicalStromingerVafaEllipticGenusTransportAt
          physicalStromingerVafaMissingSymmetricProductOffset ∧
          ¬PhysicalStromingerVafaEllipticGenusTransportAt
            physicalStromingerVafaRawDegeneracyOverclaim ∧
            ¬PhysicalStromingerVafaEllipticGenusTransportAt
              physicalStromingerVafaExactFiniteChargeOverclaim := by
  simp [PhysicalWittenFiniteVolumeIndexTransportAt,
    PhysicalStromingerVafaEllipticGenusTransportAt,
    physicalWittenIndexTransportWithoutBridge,
    physicalWittenIndexTransportInfiniteVolumeOverclaim,
    physicalStromingerVafaMissingSymmetricProductOffset,
    physicalStromingerVafaRawDegeneracyOverclaim,
    physicalStromingerVafaExactFiniteChargeOverclaim,
    physicalWitten1982FiniteVolumeIndexTransport,
    physicalStromingerVafa1996EllipticGenusTransport]

theorem
    protected_indices_distinguish_finite_volume_supertraces_elliptic_genera_and_large_charge_scope :
    PhysicalWittenFiniteVolumeIndexTransportAt
        physicalWitten1982FiniteVolumeIndexTransport ∧
      PhysicalStromingerVafaEllipticGenusTransportAt
        physicalStromingerVafa1996EllipticGenusTransport ∧
        physicalWitten1982FiniteVolumeIndexTransport.sourceProtectedValue =
            3 ∧
          physicalStromingerVafa1996EllipticGenusTransport.electricChargeSquaredHalf =
              4 ∧
            physicalStromingerVafa1996EllipticGenusTransport.symmetricProductCopyCount =
                5 ∧
              physicalStromingerVafa1996EllipticGenusTransport.cardyCentralCharge =
                  30 ∧
                ¬PhysicalWittenFiniteVolumeIndexTransportAt
                  physicalWittenIndexTransportWithoutBridge ∧
                  ¬PhysicalStromingerVafaEllipticGenusTransportAt
                    physicalStromingerVafaRawDegeneracyOverclaim ∧
                    ¬PhysicalStromingerVafaEllipticGenusTransportAt
                      physicalStromingerVafaExactFiniteChargeOverclaim := by
  simp [PhysicalWittenFiniteVolumeIndexTransportAt,
    PhysicalStromingerVafaEllipticGenusTransportAt,
    physicalWittenIndexTransportWithoutBridge,
    physicalStromingerVafaRawDegeneracyOverclaim,
    physicalStromingerVafaExactFiniteChargeOverclaim,
    physicalWitten1982FiniteVolumeIndexTransport,
    physicalStromingerVafa1996EllipticGenusTransport]

end Countermodels

namespace ModelSensitivity

def retainedContext :
    ProtectedIndexTransportContext Bool Bool Bool Bool Bool where
  selectedSourceDescription := false
  selectedTargetDescription := true
  selectedSystem := false
  selectedSourceRegime := false
  selectedTargetRegime := true
  selectedObservable := false
  selectedValue := false
  validity :=
    { validAt := fun description regime =>
        (description = false ∧ regime = false) ∨
          (description = true ∧ regime = true) }
  prediction :=
    { observableIn := fun observable regime =>
        observable = false ∧ (regime = false ∨ regime = true)
      predicts := fun regime observable value =>
        (regime = false ∨ regime = true) ∧
          observable = false ∧ value = false
      admissiblyConnected := fun source target =>
        source = false ∧ target = true
      protectedAlong := fun observable source target =>
        observable = false ∧ source = false ∧ target = true }
  describes := fun description system regime =>
    system = false ∧
      ((description = false ∧ regime = false) ∨
        (description = true ∧ regime = true))
  sourceCalculable := fun description system regime =>
    description = false ∧ system = false ∧ regime = false
  selectedTarget := fun description system regime =>
    description = true ∧ system = false ∧ regime = true
  indexedObservableFor := fun system observable =>
    system = false ∧ observable = false

def retainedModel :
    ProtectedIndexCalculationModel Bool Bool Bool Bool Bool :=
  retainedContext.modelAt false true false false true false false

def changedSourceDescriptionModel :=
  { retainedModel with sourceDescription := true }
def changedTargetDescriptionModel :=
  { retainedModel with targetDescription := false }
def changedSystemModel := { retainedModel with system := true }
def changedSourceRegimeModel := { retainedModel with sourceRegime := true }
def changedTargetRegimeModel := { retainedModel with targetRegime := false }
def changedObservableModel := { retainedModel with observable := true }
def changedValueModel := { retainedModel with value := true }
def changedValidityModel :=
  { retainedModel with validAt := fun _ _ => False }
def changedObservableAvailabilityModel :=
  { retainedModel with observableIn := fun _ _ => False }
def changedPredictionModel :=
  { retainedModel with predicts := fun _ _ _ => False }
def changedConnectionModel :=
  { retainedModel with admissiblyConnected := fun _ _ => False }
def changedProtectionModel :=
  { retainedModel with protectedAlong := fun _ _ _ => False }
def changedDescriptionRelationModel :=
  { retainedModel with describes := fun _ _ _ => False }
def changedCalculabilityModel :=
  { retainedModel with sourceCalculable := fun _ _ _ => False }
def changedTargetSelectionModel :=
  { retainedModel with selectedTarget := fun _ _ _ => False }
def changedIndexedObservableModel :=
  { retainedModel with indexedObservableFor := fun _ _ => False }

theorem source_description_is_retained :
    ¬retainedContext.SelectedProtectedIndexSemanticsAt
      changedSourceDescriptionModel := by
  intro selected
  exact Bool.noConfusion
    (congrArg ProtectedIndexCalculationModel.sourceDescription selected)

theorem target_description_is_retained :
    ¬retainedContext.SelectedProtectedIndexSemanticsAt
      changedTargetDescriptionModel := by
  intro selected
  exact Bool.noConfusion
    (congrArg ProtectedIndexCalculationModel.targetDescription selected)

theorem system_is_retained :
    ¬retainedContext.SelectedProtectedIndexSemanticsAt changedSystemModel := by
  intro selected
  exact Bool.noConfusion
    (congrArg ProtectedIndexCalculationModel.system selected)

theorem source_regime_is_retained :
    ¬retainedContext.SelectedProtectedIndexSemanticsAt
      changedSourceRegimeModel := by
  intro selected
  exact Bool.noConfusion
    (congrArg ProtectedIndexCalculationModel.sourceRegime selected)

theorem target_regime_is_retained :
    ¬retainedContext.SelectedProtectedIndexSemanticsAt
      changedTargetRegimeModel := by
  intro selected
  exact Bool.noConfusion
    (congrArg ProtectedIndexCalculationModel.targetRegime selected)

theorem observable_is_retained :
    ¬retainedContext.SelectedProtectedIndexSemanticsAt
      changedObservableModel := by
  intro selected
  exact Bool.noConfusion
    (congrArg ProtectedIndexCalculationModel.observable selected)

theorem value_is_retained :
    ¬retainedContext.SelectedProtectedIndexSemanticsAt changedValueModel := by
  intro selected
  exact Bool.noConfusion
    (congrArg ProtectedIndexCalculationModel.value selected)

theorem validity_relation_is_retained :
    ¬retainedContext.SelectedProtectedIndexSemanticsAt changedValidityModel := by
  intro selected
  have functionEquality :=
    congrArg ProtectedIndexCalculationModel.validAt selected
  have pointEquality := congrFun (congrFun functionEquality false) false
  exact Eq.mpr pointEquality (by
    simp [retainedContext, calculationModelAt])

theorem observable_availability_relation_is_retained :
    ¬retainedContext.SelectedProtectedIndexSemanticsAt
      changedObservableAvailabilityModel := by
  intro selected
  have functionEquality :=
    congrArg ProtectedIndexCalculationModel.observableIn selected
  have pointEquality := congrFun (congrFun functionEquality false) false
  exact Eq.mpr pointEquality (by
    simp [retainedContext, calculationModelAt])

theorem prediction_relation_is_retained :
    ¬retainedContext.SelectedProtectedIndexSemanticsAt
      changedPredictionModel := by
  intro selected
  have functionEquality :=
    congrArg ProtectedIndexCalculationModel.predicts selected
  have pointEquality :=
    congrFun (congrFun (congrFun functionEquality false) false) false
  exact Eq.mpr pointEquality (by
    simp [retainedContext, calculationModelAt])

theorem connection_relation_is_retained :
    ¬retainedContext.SelectedProtectedIndexSemanticsAt
      changedConnectionModel := by
  intro selected
  have functionEquality :=
    congrArg ProtectedIndexCalculationModel.admissiblyConnected selected
  have pointEquality := congrFun (congrFun functionEquality false) true
  exact Eq.mpr pointEquality (by
    simp [retainedContext, calculationModelAt])

theorem protection_relation_is_retained :
    ¬retainedContext.SelectedProtectedIndexSemanticsAt
      changedProtectionModel := by
  intro selected
  have functionEquality :=
    congrArg ProtectedIndexCalculationModel.protectedAlong selected
  have pointEquality :=
    congrFun (congrFun (congrFun functionEquality false) false) true
  exact Eq.mpr pointEquality (by
    simp [retainedContext, calculationModelAt])

theorem description_relation_is_retained :
    ¬retainedContext.SelectedProtectedIndexSemanticsAt
      changedDescriptionRelationModel := by
  intro selected
  have functionEquality :=
    congrArg ProtectedIndexCalculationModel.describes selected
  have pointEquality :=
    congrFun (congrFun (congrFun functionEquality false) false) false
  exact Eq.mpr pointEquality (by
    simp [retainedContext, calculationModelAt])

theorem calculability_relation_is_retained :
    ¬retainedContext.SelectedProtectedIndexSemanticsAt
      changedCalculabilityModel := by
  intro selected
  have functionEquality :=
    congrArg ProtectedIndexCalculationModel.sourceCalculable selected
  have pointEquality :=
    congrFun (congrFun (congrFun functionEquality false) false) false
  exact Eq.mpr pointEquality (by
    simp [retainedContext, calculationModelAt])

theorem target_selection_relation_is_retained :
    ¬retainedContext.SelectedProtectedIndexSemanticsAt
      changedTargetSelectionModel := by
  intro selected
  have functionEquality :=
    congrArg ProtectedIndexCalculationModel.selectedTarget selected
  have pointEquality :=
    congrFun (congrFun (congrFun functionEquality true) false) true
  exact Eq.mpr pointEquality (by
    simp [retainedContext, calculationModelAt])

theorem indexed_observable_relation_is_retained :
    ¬retainedContext.SelectedProtectedIndexSemanticsAt
      changedIndexedObservableModel := by
  intro selected
  have functionEquality :=
    congrArg ProtectedIndexCalculationModel.indexedObservableFor selected
  have pointEquality := congrFun (congrFun functionEquality false) false
  exact Eq.mpr pointEquality (by
    simp [retainedContext, calculationModelAt])

theorem all_sixteen_protected_index_model_components_are_observable :
    (¬retainedContext.SelectedProtectedIndexSemanticsAt
        changedSourceDescriptionModel) ∧
      (¬retainedContext.SelectedProtectedIndexSemanticsAt
        changedTargetDescriptionModel) ∧
      (¬retainedContext.SelectedProtectedIndexSemanticsAt
        changedSystemModel) ∧
      (¬retainedContext.SelectedProtectedIndexSemanticsAt
        changedSourceRegimeModel) ∧
      (¬retainedContext.SelectedProtectedIndexSemanticsAt
        changedTargetRegimeModel) ∧
      (¬retainedContext.SelectedProtectedIndexSemanticsAt
        changedObservableModel) ∧
      (¬retainedContext.SelectedProtectedIndexSemanticsAt
        changedValueModel) ∧
      (¬retainedContext.SelectedProtectedIndexSemanticsAt
        changedValidityModel) ∧
      (¬retainedContext.SelectedProtectedIndexSemanticsAt
        changedObservableAvailabilityModel) ∧
      (¬retainedContext.SelectedProtectedIndexSemanticsAt
        changedPredictionModel) ∧
      (¬retainedContext.SelectedProtectedIndexSemanticsAt
        changedConnectionModel) ∧
      (¬retainedContext.SelectedProtectedIndexSemanticsAt
        changedProtectionModel) ∧
      (¬retainedContext.SelectedProtectedIndexSemanticsAt
        changedDescriptionRelationModel) ∧
      (¬retainedContext.SelectedProtectedIndexSemanticsAt
        changedCalculabilityModel) ∧
      (¬retainedContext.SelectedProtectedIndexSemanticsAt
        changedTargetSelectionModel) ∧
      (¬retainedContext.SelectedProtectedIndexSemanticsAt
        changedIndexedObservableModel) := by
  exact
    ⟨source_description_is_retained, target_description_is_retained,
      system_is_retained, source_regime_is_retained,
      target_regime_is_retained, observable_is_retained, value_is_retained,
      validity_relation_is_retained,
      observable_availability_relation_is_retained,
      prediction_relation_is_retained, connection_relation_is_retained,
      protection_relation_is_retained, description_relation_is_retained,
      calculability_relation_is_retained,
      target_selection_relation_is_retained,
      indexed_observable_relation_is_retained⟩

inductive SelectedProtectedIndexTransportIndex where
  | sourceDescription
  | targetDescription
  | system
  | sourceRegime
  | targetRegime
  | observable
  | value
deriving DecidableEq, Repr

def mutateSelectedProtectedIndexTransportIndex :
    SelectedProtectedIndexTransportIndex →
      ProtectedIndexCalculationModel Bool Bool Bool Bool Bool
  | .sourceDescription => changedSourceDescriptionModel
  | .targetDescription => changedTargetDescriptionModel
  | .system => changedSystemModel
  | .sourceRegime => changedSourceRegimeModel
  | .targetRegime => changedTargetRegimeModel
  | .observable => changedObservableModel
  | .value => changedValueModel

inductive ProtectedIndexTransportRetainedFamily where
  | validAt
  | observableIn
  | predicts
  | admissiblyConnected
  | protectedAlong
  | describes
  | sourceCalculable
  | selectedTarget
  | indexedObservableFor
deriving DecidableEq, Repr

def mutateProtectedIndexTransportRetainedFamily :
    ProtectedIndexTransportRetainedFamily →
      ProtectedIndexCalculationModel Bool Bool Bool Bool Bool
  | .validAt => changedValidityModel
  | .observableIn => changedObservableAvailabilityModel
  | .predicts => changedPredictionModel
  | .admissiblyConnected => changedConnectionModel
  | .protectedAlong => changedProtectionModel
  | .describes => changedDescriptionRelationModel
  | .sourceCalculable => changedCalculabilityModel
  | .selectedTarget => changedTargetSelectionModel
  | .indexedObservableFor => changedIndexedObservableModel

theorem retained_model_realizes_nonvacuous_protected_index_transport :
    retainedModel.NonvacuousProtectedIndexTransportAt := by
  simp [
    ProtectedIndexCalculationModel.NonvacuousProtectedIndexTransportAt,
    retainedModel, retainedContext, modelAt, calculationModelAt]

theorem all_seven_protected_index_indices_change_direct_semantics :
    ∀ index : SelectedProtectedIndexTransportIndex,
      retainedModel.NonvacuousProtectedIndexTransportAt ∧
        ¬ProtectedIndexCalculationModel.NonvacuousProtectedIndexTransportAt
          (mutateSelectedProtectedIndexTransportIndex index) := by
  intro index
  cases index <;>
    simp [
      mutateSelectedProtectedIndexTransportIndex,
      ProtectedIndexCalculationModel.NonvacuousProtectedIndexTransportAt,
      changedSourceDescriptionModel, changedTargetDescriptionModel,
      changedSystemModel, changedSourceRegimeModel, changedTargetRegimeModel,
      changedObservableModel, changedValueModel, retainedModel,
      retainedContext, modelAt, calculationModelAt]

theorem all_nine_protected_index_relation_families_change_direct_semantics :
    ∀ family : ProtectedIndexTransportRetainedFamily,
      retainedModel.NonvacuousProtectedIndexTransportAt ∧
        ¬ProtectedIndexCalculationModel.NonvacuousProtectedIndexTransportAt
          (mutateProtectedIndexTransportRetainedFamily family) := by
  intro family
  cases family <;>
    simp [
      mutateProtectedIndexTransportRetainedFamily,
      ProtectedIndexCalculationModel.NonvacuousProtectedIndexTransportAt,
      changedValidityModel, changedObservableAvailabilityModel,
      changedPredictionModel, changedConnectionModel,
      changedProtectionModel, changedDescriptionRelationModel,
      changedCalculabilityModel, changedTargetSelectionModel,
      changedIndexedObservableModel, retainedModel, retainedContext, modelAt,
      calculationModelAt]

end ModelSensitivity

end ProtectedIndexTransportContext

end PhysicsLogic.Framework
