import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Paradigm.ScaleAndRegime
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# Operational Measurement Error and Disturbance

Heisenberg 1927 and Ozawa 2003 independently use one narrow technical
organization: select a concrete measurement intervention, represent its
error for one observable and its disturbance of another, calculate a
quantitative tradeoff, and retain that this is an operational apparatus
claim rather than a prepared-state dispersion theorem.

The context owns the complete selected measurement instance. Exact semantics
therefore cannot be certified by changing the description, states,
intervention, apparatus, observables, quantitative outputs, or regime carried
by a candidate model.

The prepared state and the state supplied to the interaction are distinct
indices.  A route must explicitly relate them: Heisenberg's microscope uses
the same electron state in both roles, while Ozawa's indirect model embeds
the prepared object state into an object-probe product input.

Heisenberg's optical-recoil estimate and Ozawa's operator measurement-model
derivation remain distinct through their selected measurement data and
paper-local tradeoff and scope predicates; the shared model does not replace
them by a route label. Diffraction, Compton recoil, operator commutators,
correlation terms, corrected inequalities, quadrature transducers, and
experimental proposals remain paper-local.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.ExplanationModes
open PhysicsLogic.Paradigm.ScaleAndRegime

universe
  uDescription uSystem uState uPreparation uIntervention uProcedure
  uApparatus uObservable uRecord uError uDisturbance uBound uRegime
  uDerivation uTheory uWorld

/--
The proof-free apparatus structure selected by one operational tradeoff route.
It stores the physical data but no calculation or explanatory proof.
-/
structure OperationalTradeoffStructuralConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Preparation : Type uPreparation)
    (Intervention : Type uIntervention)
    (Procedure : Type uProcedure)
    (Apparatus : Type uApparatus)
    (Observable : Type uObservable)
    (Record : Type uRecord)
    (Error : Type uError)
    (Disturbance : Type uDisturbance)
    (Bound : Type uBound)
    (Regime : Type uRegime) where
  description : Description
  system : System
  preparedState : State
  interactionInputState : State
  postState : State
  preparation : Preparation
  intervention : Intervention
  procedure : Procedure
  apparatus : Apparatus
  measuredObservable : Observable
  disturbedObservable : Observable
  record : Record
  error : Error
  disturbance : Disturbance
  bound : Bound
  regime : Regime

/--
The selected apparatus-specific quantitative tradeoff. It retains the two
observables whose error and disturbance are related, while omitting the
preparation, intervention, record, representations, calculation, and scope
relations that explain why the tradeoff obtains.
-/
structure OperationalErrorDisturbanceTradeoffPhenomenon
    (System : Type uSystem)
    (State : Type uState)
    (Procedure : Type uProcedure)
    (Apparatus : Type uApparatus)
    (Observable : Type uObservable)
    (Error : Type uError)
    (Disturbance : Type uDisturbance)
    (Bound : Type uBound)
    (Regime : Type uRegime) where
  system : System
  interactionInputState : State
  procedure : Procedure
  apparatus : Apparatus
  measuredObservable : Observable
  disturbedObservable : Observable
  error : Error
  disturbance : Disturbance
  bound : Bound
  regime : Regime

structure OperationalErrorDisturbanceModel
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Preparation : Type uPreparation)
    (Intervention : Type uIntervention)
    (Procedure : Type uProcedure)
    (Apparatus : Type uApparatus)
    (Observable : Type uObservable)
    (Record : Type uRecord)
    (Error : Type uError)
    (Disturbance : Type uDisturbance)
    (Bound : Type uBound)
    (Regime : Type uRegime) where
  description : Description
  system : System
  preparedState : State
  interactionInputState : State
  postState : State
  preparation : Preparation
  intervention : Intervention
  procedure : Procedure
  apparatus : Apparatus
  measuredObservable : Observable
  disturbedObservable : Observable
  record : Record
  error : Error
  disturbance : Disturbance
  bound : Bound
  regime : Regime
  validAt : Description -> Regime -> Prop
  preparesAt : Preparation -> System -> State -> Regime -> Prop
  preparationSuppliesInteractionInputAt :
    Preparation -> System -> State -> State -> Regime -> Prop
  performsAt :
    Procedure -> Apparatus -> Intervention -> System ->
      State -> State -> Record -> Regime -> Prop
  measuredObservableSelectedAt : Observable -> System -> Regime -> Prop
  disturbedObservableSelectedAt : Observable -> System -> Regime -> Prop
  errorRepresentsOutputDeviationAt :
    Error -> Observable -> Procedure -> Apparatus -> State -> Regime -> Prop
  disturbanceRepresentsObservableChangeAt :
    Disturbance -> Observable -> Intervention -> State -> Regime -> Prop
  operationalTradeoffCalculatedAt :
    Error -> Disturbance -> Bound -> Procedure -> Apparatus -> System ->
      State -> Regime -> Prop
  operationalScopeRetainedAt :
    Procedure -> Apparatus -> System -> Regime -> Prop
  identifiedWithPreparedStateDispersionAt :
    Error -> Disturbance -> State -> Regime -> Prop

/--
Proof-free source constraint for one paper-local operational-tradeoff
derivation. It retains the exact selected measurement model, a typed
derivation token, and the proposition-valued interpretation of that token,
but no proof that the derivation obtains and no tradeoff output.
-/
structure OperationalErrorDisturbanceSourceConstraint
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Preparation : Type uPreparation)
    (Intervention : Type uIntervention)
    (Procedure : Type uProcedure)
    (Apparatus : Type uApparatus)
    (Observable : Type uObservable)
    (Record : Type uRecord)
    (Error : Type uError)
    (Disturbance : Type uDisturbance)
    (Bound : Type uBound)
    (Regime : Type uRegime)
    (Derivation : Type uDerivation) where
  model : OperationalErrorDisturbanceModel
    Description System State Preparation Intervention Procedure Apparatus
      Observable Record Error Disturbance Bound Regime
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

structure OperationalErrorDisturbanceTheory
    (Theory : Type uTheory)
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Preparation : Type uPreparation)
    (Intervention : Type uIntervention)
    (Procedure : Type uProcedure)
    (Apparatus : Type uApparatus)
    (Observable : Type uObservable)
    (Record : Type uRecord)
    (Error : Type uError)
    (Disturbance : Type uDisturbance)
    (Bound : Type uBound)
    (Regime : Type uRegime) where
  theory : Theory
  model : OperationalErrorDisturbanceModel
    Description System State Preparation Intervention Procedure Apparatus
      Observable Record Error Disturbance Bound Regime

structure OperationalErrorDisturbanceWorld
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Preparation : Type uPreparation)
    (Intervention : Type uIntervention)
    (Procedure : Type uProcedure)
    (Apparatus : Type uApparatus)
    (Observable : Type uObservable)
    (Record : Type uRecord)
    (Error : Type uError)
    (Disturbance : Type uDisturbance)
    (Bound : Type uBound)
    (Regime : Type uRegime) where
  world : World
  model : OperationalErrorDisturbanceModel
    Description System State Preparation Intervention Procedure Apparatus
      Observable Record Error Disturbance Bound Regime

inductive OperationalErrorDisturbanceClaim where
  | selectedOperationalSemantics
  | selectedMeasurementSetup
  | preparationSuppliesInteractionInput
  | errorRepresentation
  | disturbanceRepresentation
  | operationalTradeoffCalculation
  | quantitativeOperationalTradeoff
  | qualifiedOperationalScope
  | preparedStateDispersionIdentificationExcluded
  | routeApplicable
  | establishedOperationalErrorDisturbance
deriving DecidableEq, Repr

structure OperationalErrorDisturbanceInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Preparation : Type uPreparation)
    (Intervention : Type uIntervention)
    (Procedure : Type uProcedure)
    (Apparatus : Type uApparatus)
    (Observable : Type uObservable)
    (Record : Type uRecord)
    (Error : Type uError)
    (Disturbance : Type uDisturbance)
    (Bound : Type uBound)
    (Regime : Type uRegime) where
  theoryUsesOperationalErrorDisturbanceModel :
    Theory -> OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime -> Prop
  operationalErrorDisturbanceModelRepresentsWorld :
    OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime -> World -> Prop
  theoryClaim :
    Theory -> OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime ->
      OperationalErrorDisturbanceClaim -> Prop
  physicalClaim :
    World -> OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime ->
      OperationalErrorDisturbanceClaim -> Prop

structure OperationalErrorDisturbanceContext
    (Description : Type uDescription)
    (System : Type uSystem)
    (State : Type uState)
    (Preparation : Type uPreparation)
    (Intervention : Type uIntervention)
    (Procedure : Type uProcedure)
    (Apparatus : Type uApparatus)
    (Observable : Type uObservable)
    (Record : Type uRecord)
    (Error : Type uError)
    (Disturbance : Type uDisturbance)
    (Bound : Type uBound)
    (Regime : Type uRegime) where
  selectedDescription : Description
  selectedSystem : System
  selectedPreparedState : State
  selectedInteractionInputState : State
  selectedPostState : State
  selectedPreparation : Preparation
  selectedIntervention : Intervention
  selectedProcedure : Procedure
  selectedApparatus : Apparatus
  selectedMeasuredObservable : Observable
  selectedDisturbedObservable : Observable
  selectedRecord : Record
  selectedError : Error
  selectedDisturbance : Disturbance
  selectedBound : Bound
  selectedRegime : Regime
  validity : ValidityContext Description Regime
  preparesAt : Preparation -> System -> State -> Regime -> Prop
  preparationSuppliesInteractionInputAt :
    Preparation -> System -> State -> State -> Regime -> Prop
  performsAt :
    Procedure -> Apparatus -> Intervention -> System ->
      State -> State -> Record -> Regime -> Prop
  measuredObservableSelectedAt : Observable -> System -> Regime -> Prop
  disturbedObservableSelectedAt : Observable -> System -> Regime -> Prop
  errorRepresentsOutputDeviationAt :
    Error -> Observable -> Procedure -> Apparatus -> State -> Regime -> Prop
  disturbanceRepresentsObservableChangeAt :
    Disturbance -> Observable -> Intervention -> State -> Regime -> Prop
  operationalTradeoffCalculatedAt :
    Error -> Disturbance -> Bound -> Procedure -> Apparatus -> System ->
      State -> Regime -> Prop
  operationalScopeRetainedAt :
    Procedure -> Apparatus -> System -> Regime -> Prop
  identifiedWithPreparedStateDispersionAt :
    Error -> Disturbance -> State -> Regime -> Prop

namespace OperationalErrorDisturbanceModel

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {State : Type uState}
  {Preparation : Type uPreparation}
  {Intervention : Type uIntervention}
  {Procedure : Type uProcedure}
  {Apparatus : Type uApparatus}
  {Observable : Type uObservable}
  {Record : Type uRecord}
  {Error : Type uError}
  {Disturbance : Type uDisturbance}
  {Bound : Type uBound}
  {Regime : Type uRegime}

def SelectedOperationalMeasurementSetup
    (model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime) : Prop :=
  model.validAt model.description model.regime ∧
    model.preparesAt
        model.preparation model.system model.preparedState model.regime ∧
      model.preparationSuppliesInteractionInputAt
          model.preparation model.system model.preparedState
            model.interactionInputState model.regime ∧
        model.performsAt
            model.procedure model.apparatus model.intervention model.system
              model.interactionInputState model.postState model.record
                model.regime ∧
          model.measuredObservableSelectedAt
              model.measuredObservable model.system model.regime ∧
            model.disturbedObservableSelectedAt
              model.disturbedObservable model.system model.regime

def ErrorDisturbanceRepresentation
    (model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime) : Prop :=
  model.errorRepresentsOutputDeviationAt
      model.error model.measuredObservable model.procedure model.apparatus
        model.interactionInputState model.regime ∧
    model.disturbanceRepresentsObservableChangeAt
      model.disturbance model.disturbedObservable model.intervention
        model.interactionInputState model.regime

def OperationalTradeoffCalculation
    (model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime) : Prop :=
  model.SelectedOperationalMeasurementSetup ->
    model.ErrorDisturbanceRepresentation ∧
      model.operationalTradeoffCalculatedAt
        model.error model.disturbance model.bound model.procedure
          model.apparatus model.system model.interactionInputState model.regime

def OperationalTradeoffResult
    (model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime) : Prop :=
  model.SelectedOperationalMeasurementSetup ∧
    model.OperationalTradeoffCalculation ∧
      model.ErrorDisturbanceRepresentation ∧
        model.operationalTradeoffCalculatedAt
          model.error model.disturbance model.bound model.procedure
            model.apparatus model.system model.interactionInputState model.regime

def OperationalScopeInterpretation
    (model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime) : Prop :=
  model.OperationalTradeoffResult ->
    model.operationalScopeRetainedAt
        model.procedure model.apparatus model.system model.regime ∧
      ¬model.identifiedWithPreparedStateDispersionAt
        model.error model.disturbance model.preparedState model.regime

/--
The complete apparatus-level content used by the shared route, stated
directly on a proof-free model.  In particular, the negative final conjunct
keeps operational error and disturbance distinct from prepared-state
dispersion rather than treating that distinction as metadata.
-/
def NonvacuousOperationalErrorDisturbanceAt
    (model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime) : Prop :=
  model.validAt model.description model.regime ∧
    model.preparesAt
        model.preparation model.system model.preparedState model.regime ∧
      model.preparationSuppliesInteractionInputAt
          model.preparation model.system model.preparedState
            model.interactionInputState model.regime ∧
        model.performsAt
            model.procedure model.apparatus model.intervention model.system
              model.interactionInputState model.postState model.record
                model.regime ∧
          model.measuredObservableSelectedAt
              model.measuredObservable model.system model.regime ∧
            model.disturbedObservableSelectedAt
                model.disturbedObservable model.system model.regime ∧
              model.errorRepresentsOutputDeviationAt
                  model.error model.measuredObservable model.procedure
                    model.apparatus model.interactionInputState model.regime ∧
                model.disturbanceRepresentsObservableChangeAt
                    model.disturbance model.disturbedObservable
                      model.intervention model.interactionInputState
                        model.regime ∧
                  model.operationalTradeoffCalculatedAt
                      model.error model.disturbance model.bound model.procedure
                        model.apparatus model.system model.interactionInputState
                          model.regime ∧
                    model.operationalScopeRetainedAt
                        model.procedure model.apparatus model.system
                          model.regime ∧
                      ¬model.identifiedWithPreparedStateDispersionAt
                        model.error model.disturbance model.preparedState
                          model.regime

/-- The complete typed structural constraint selected by this model. -/
def selectedOperationalTradeoffStructuralConstraint
    (model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime) :
    OperationalTradeoffStructuralConstraint
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime where
  description := model.description
  system := model.system
  preparedState := model.preparedState
  interactionInputState := model.interactionInputState
  postState := model.postState
  preparation := model.preparation
  intervention := model.intervention
  procedure := model.procedure
  apparatus := model.apparatus
  measuredObservable := model.measuredObservable
  disturbedObservable := model.disturbedObservable
  record := model.record
  error := model.error
  disturbance := model.disturbance
  bound := model.bound
  regime := model.regime

/-- Exact proof-free source constraint selected by a model and derivation. -/
def selectedOperationalErrorDisturbanceSourceConstraint
    (model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    OperationalErrorDisturbanceSourceConstraint
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime Derivation where
  model := model
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The exact quantitative operational tradeoff selected by this model. -/
def selectedOperationalErrorDisturbanceTradeoffPhenomenon
    (model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime) :
    OperationalErrorDisturbanceTradeoffPhenomenon
      System State Procedure Apparatus Observable Error Disturbance Bound
        Regime where
  system := model.system
  interactionInputState := model.interactionInputState
  procedure := model.procedure
  apparatus := model.apparatus
  measuredObservable := model.measuredObservable
  disturbedObservable := model.disturbedObservable
  error := model.error
  disturbance := model.disturbance
  bound := model.bound
  regime := model.regime

end OperationalErrorDisturbanceModel

namespace OperationalErrorDisturbanceContext

variable
  {Description : Type uDescription}
  {System : Type uSystem}
  {State : Type uState}
  {Preparation : Type uPreparation}
  {Intervention : Type uIntervention}
  {Procedure : Type uProcedure}
  {Apparatus : Type uApparatus}
  {Observable : Type uObservable}
  {Record : Type uRecord}
  {Error : Type uError}
  {Disturbance : Type uDisturbance}
  {Bound : Type uBound}
  {Regime : Type uRegime}
  (context : OperationalErrorDisturbanceContext
    Description System State Preparation Intervention Procedure Apparatus
      Observable Record Error Disturbance Bound Regime)

def modelAt
    (description : Description)
    (system : System)
    (preparedState interactionInputState postState : State)
    (preparation : Preparation)
    (intervention : Intervention)
    (procedure : Procedure)
    (apparatus : Apparatus)
    (measuredObservable disturbedObservable : Observable)
    (record : Record)
    (error : Error)
    (disturbance : Disturbance)
    (bound : Bound)
    (regime : Regime) :
    OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime :=
  {
    description := description
    system := system
    preparedState := preparedState
    interactionInputState := interactionInputState
    postState := postState
    preparation := preparation
    intervention := intervention
    procedure := procedure
    apparatus := apparatus
    measuredObservable := measuredObservable
    disturbedObservable := disturbedObservable
    record := record
    error := error
    disturbance := disturbance
    bound := bound
    regime := regime
    validAt := context.validity.validAt
    preparesAt := context.preparesAt
    preparationSuppliesInteractionInputAt :=
      context.preparationSuppliesInteractionInputAt
    performsAt := context.performsAt
    measuredObservableSelectedAt := context.measuredObservableSelectedAt
    disturbedObservableSelectedAt := context.disturbedObservableSelectedAt
    errorRepresentsOutputDeviationAt :=
      context.errorRepresentsOutputDeviationAt
    disturbanceRepresentsObservableChangeAt :=
      context.disturbanceRepresentsObservableChangeAt
    operationalTradeoffCalculatedAt := context.operationalTradeoffCalculatedAt
    operationalScopeRetainedAt := context.operationalScopeRetainedAt
    identifiedWithPreparedStateDispersionAt :=
      context.identifiedWithPreparedStateDispersionAt
  }

/-- The unique proof-free model for the context-selected measurement run. -/
def selectedModel :
    OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime :=
  context.modelAt
    context.selectedDescription context.selectedSystem
      context.selectedPreparedState context.selectedInteractionInputState
        context.selectedPostState context.selectedPreparation
          context.selectedIntervention context.selectedProcedure
            context.selectedApparatus context.selectedMeasuredObservable
              context.selectedDisturbedObservable context.selectedRecord
                context.selectedError context.selectedDisturbance
                  context.selectedBound context.selectedRegime

/-- Exact equality with the unique context-selected measurement model. -/
def SelectedOperationalErrorDisturbanceSemanticsAt
    (model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime) : Prop :=
  model = context.selectedModel

def SelectedOperationalMeasurementSetupAt
    (_context : OperationalErrorDisturbanceContext
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime)
    (model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime) : Prop :=
  model.SelectedOperationalMeasurementSetup

def OperationalTradeoffCalculationAt
    (_context : OperationalErrorDisturbanceContext
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime)
    (model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime) : Prop :=
  model.OperationalTradeoffCalculation

def OperationalTradeoffResultAt
    (_context : OperationalErrorDisturbanceContext
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime)
    (model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime) : Prop :=
  model.OperationalTradeoffResult

def OperationalScopeInterpretationAt
    (_context : OperationalErrorDisturbanceContext
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime)
    (model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime) : Prop :=
  model.OperationalScopeInterpretation

def OperationalErrorDisturbanceRouteApplicableAt
    (model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime) : Prop :=
  context.SelectedOperationalErrorDisturbanceSemanticsAt model ∧
    context.SelectedOperationalMeasurementSetupAt model ∧
      context.OperationalTradeoffCalculationAt model ∧
        context.OperationalScopeInterpretationAt model

/-!
The structural projection is route-bounded. Satisfaction requires the exact
selected model, an inhabited measurement setup, quantitative representations
and tradeoff calculation, retained operational scope, and explicit exclusion
of prepared-state-dispersion identification. The explained phenomenon is only
the selected apparatus-specific quantitative tradeoff.
-/
def toStructuralExplanationContext
    (model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime) :
    StructuralExplanationContext
      (OperationalErrorDisturbanceModel
        Description System State Preparation Intervention Procedure Apparatus
          Observable Record Error Disturbance Bound Regime)
      (OperationalTradeoffStructuralConstraint
        Description System State Preparation Intervention Procedure Apparatus
          Observable Record Error Disturbance Bound Regime)
      (OperationalErrorDisturbanceTradeoffPhenomenon
        System State Procedure Apparatus Observable Error Disturbance Bound
          Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint = model.selectedOperationalTradeoffStructuralConstraint ∧
        regime = model.regime ∧
          context.OperationalErrorDisturbanceRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = model ∧
      phenomenon =
          model.selectedOperationalErrorDisturbanceTradeoffPhenomenon ∧
        regime = model.regime ∧
          candidate.operationalTradeoffCalculatedAt
            candidate.error candidate.disturbance candidate.bound
              candidate.procedure candidate.apparatus candidate.system
                candidate.interactionInputState candidate.regime

/-!
The source-sensitive projection additionally requires one realized typed
paper derivation. The physical measurement route and apparatus-specific
tradeoff phenomenon remain exactly those of the ordinary projection.
-/
def toSourceStructuralExplanationContext
    (model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (OperationalErrorDisturbanceModel
        Description System State Preparation Intervention Procedure Apparatus
          Observable Record Error Disturbance Bound Regime)
      (OperationalErrorDisturbanceSourceConstraint
        Description System State Preparation Intervention Procedure Apparatus
          Observable Record Error Disturbance Bound Regime Derivation)
      (OperationalErrorDisturbanceTradeoffPhenomenon
        System State Procedure Apparatus Observable Error Disturbance Bound
          Regime)
      Regime where
  satisfies := fun candidate constraint regime =>
    candidate = model ∧
      constraint =
          model.selectedOperationalErrorDisturbanceSourceConstraint
            sourceDerivation derivationObtains ∧
        regime = model.regime ∧
          derivationObtains sourceDerivation ∧
            (context.toStructuralExplanationContext model).satisfies
              candidate model.selectedOperationalTradeoffStructuralConstraint
                regime
  phenomenonObtains :=
    (context.toStructuralExplanationContext model).phenomenonObtains

/--
The complete selected operational route structurally explains its scoped
apparatus-specific quantitative tradeoff.
-/
def RouteStructuralOperationalTradeoffExplanationAt
    (model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime) : Prop :=
  (context.toStructuralExplanationContext model).StructurallyExplains model
    model.selectedOperationalErrorDisturbanceTradeoffPhenomenon model.regime

/-- Source-sensitive explanation by one typed paper-local derivation. -/
def SourceStructuralOperationalTradeoffExplanationAt
    (model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    |>.StructurallyExplains model
      model.selectedOperationalErrorDisturbanceTradeoffPhenomenon model.regime

def EstablishedOperationalErrorDisturbanceAt
    (model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime) : Prop :=
  context.SelectedOperationalErrorDisturbanceSemanticsAt model ∧
    model.NonvacuousOperationalErrorDisturbanceAt

theorem established_result_iff_selected_semantics_and_nonvacuous
    {model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime} :
    context.EstablishedOperationalErrorDisturbanceAt model ↔
      context.SelectedOperationalErrorDisturbanceSemanticsAt model ∧
        model.NonvacuousOperationalErrorDisturbanceAt := by
  rfl

def SharedClaimHoldsAt
    (model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime) :
    OperationalErrorDisturbanceClaim -> Prop
  | .selectedOperationalSemantics =>
      context.SelectedOperationalErrorDisturbanceSemanticsAt model
  | .selectedMeasurementSetup =>
      context.SelectedOperationalMeasurementSetupAt model
  | .preparationSuppliesInteractionInput =>
      model.preparationSuppliesInteractionInputAt
        model.preparation model.system model.preparedState
          model.interactionInputState model.regime
  | .errorRepresentation =>
      model.errorRepresentsOutputDeviationAt
        model.error model.measuredObservable model.procedure model.apparatus
          model.interactionInputState model.regime
  | .disturbanceRepresentation =>
      model.disturbanceRepresentsObservableChangeAt
        model.disturbance model.disturbedObservable model.intervention
          model.interactionInputState model.regime
  | .operationalTradeoffCalculation =>
      context.OperationalTradeoffCalculationAt model
  | .quantitativeOperationalTradeoff =>
      model.operationalTradeoffCalculatedAt
        model.error model.disturbance model.bound model.procedure
          model.apparatus model.system model.interactionInputState model.regime
  | .qualifiedOperationalScope =>
      model.operationalScopeRetainedAt
        model.procedure model.apparatus model.system model.regime
  | .preparedStateDispersionIdentificationExcluded =>
      ¬model.identifiedWithPreparedStateDispersionAt
        model.error model.disturbance model.preparedState model.regime
  | .routeApplicable =>
      context.OperationalErrorDisturbanceRouteApplicableAt model
  | .establishedOperationalErrorDisturbance =>
      context.EstablishedOperationalErrorDisturbanceAt model

def measurementTheoryAt
    {Theory : Type uTheory}
    (theory : Theory)
    (model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime) :
    OperationalErrorDisturbanceTheory
      Theory Description System State Preparation Intervention Procedure
        Apparatus Observable Record Error Disturbance Bound Regime :=
  ⟨theory, model⟩

def measurementWorldAt
    {World : Type uWorld}
    (world : World)
    (model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime) :
    OperationalErrorDisturbanceWorld
      World Description System State Preparation Intervention Procedure
        Apparatus Observable Record Error Disturbance Bound Regime :=
  ⟨world, model⟩

def toTheoryModelContext
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : OperationalErrorDisturbanceInterpretation
      Theory World Description System State Preparation Intervention Procedure
        Apparatus Observable Record Error Disturbance Bound Regime) :
    TheoryModelContext
      (OperationalErrorDisturbanceWorld
        World Description System State Preparation Intervention Procedure
          Apparatus Observable Record Error Disturbance Bound Regime)
      (OperationalErrorDisturbanceTheory
        Theory Description System State Preparation Intervention Procedure
          Apparatus Observable Record Error Disturbance Bound Regime)
      (OperationalErrorDisturbanceModel
        Description System State Preparation Intervention Procedure Apparatus
          Observable Record Error Disturbance Bound Regime)
      OperationalErrorDisturbanceClaim Unit where
  modelOf model theoryUse :=
    theoryUse.model = model ∧
      context.SelectedOperationalErrorDisturbanceSemanticsAt model ∧
        context.SelectedOperationalMeasurementSetupAt model ∧
          interpretation.theoryUsesOperationalErrorDisturbanceModel
            theoryUse.theory model
  represents model representedWorld _ :=
    representedWorld.model = model ∧
      context.SelectedOperationalErrorDisturbanceSemanticsAt model ∧
        context.SelectedOperationalMeasurementSetupAt model ∧
          interpretation.operationalErrorDisturbanceModelRepresentsWorld
            model representedWorld.world
  modelEntails model claim _ := context.SharedClaimHoldsAt model claim
  theoryEntails theoryUse claim _ :=
    interpretation.theoryUsesOperationalErrorDisturbanceModel
        theoryUse.theory theoryUse.model ∧
      interpretation.theoryClaim theoryUse.theory theoryUse.model claim
  trueIn representedWorld claim _ :=
    interpretation.operationalErrorDisturbanceModelRepresentsWorld
        representedWorld.model representedWorld.world ∧
      interpretation.physicalClaim
        representedWorld.world representedWorld.model claim

def TheoryModelGroundingAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : OperationalErrorDisturbanceInterpretation
      Theory World Description System State Preparation Intervention Procedure
        Apparatus Observable Record Error Disturbance Bound Regime)
    (theory : Theory) (world : World)
    (model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime) : Prop :=
  let theoryUse := measurementTheoryAt theory model
  let representedWorld := measurementWorldAt world model
  (context.toTheoryModelContext interpretation
      |>.ModelConclusionsTransferToTheory model theoryUse ()) ∧
    (context.toTheoryModelContext interpretation
      |>.ModelConclusionsAreWorldSound model representedWorld ())

def TheoryModelGroundedOperationalErrorDisturbanceAt
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : OperationalErrorDisturbanceInterpretation
      Theory World Description System State Preparation Intervention Procedure
        Apparatus Observable Record Error Disturbance Bound Regime)
    (theory : Theory) (world : World)
    (model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime) : Prop :=
  context.EstablishedOperationalErrorDisturbanceAt model ∧
    context.TheoryModelGroundingAt interpretation theory world model

theorem setup_calculation_and_scope_make_route_applicable
    {model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime}
    (selected : context.SelectedOperationalErrorDisturbanceSemanticsAt model)
    (setup : context.SelectedOperationalMeasurementSetupAt model)
    (calculation : context.OperationalTradeoffCalculationAt model)
    (scope : context.OperationalScopeInterpretationAt model) :
    context.OperationalErrorDisturbanceRouteApplicableAt model :=
  ⟨selected, setup, calculation, scope⟩

theorem applicable_route_establishes_operational_error_disturbance
    {model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime}
    (applicable : context.OperationalErrorDisturbanceRouteApplicableAt model) :
    context.EstablishedOperationalErrorDisturbanceAt model := by
  rcases applicable with ⟨selected, setup, calculation, scope⟩
  rcases calculation setup with ⟨representation, tradeoff⟩
  have result : context.OperationalTradeoffResultAt model :=
    ⟨setup, calculation, representation, tradeoff⟩
  rcases scope result with ⟨qualified, notDispersion⟩
  rcases setup with
    ⟨valid, prepared, inputBridge, performed, measured, disturbed⟩
  exact
    ⟨selected, valid, prepared, inputBridge, performed, measured, disturbed,
      representation.1, representation.2, tradeoff, qualified, notDispersion⟩

/--
The selected operational-tradeoff constraint necessitates the quantitative
phenomenon by applying its retained calculation to the inhabited setup.
-/
theorem selected_operational_tradeoff_constraint_necessitates_phenomenon
    (model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime) :
    forall candidate,
      (context.toStructuralExplanationContext model).satisfies candidate
          model.selectedOperationalTradeoffStructuralConstraint model.regime ->
        (context.toStructuralExplanationContext model).phenomenonObtains
          candidate
            model.selectedOperationalErrorDisturbanceTradeoffPhenomenon
              model.regime := by
  intro candidate satisfied
  rcases satisfied with
    ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
  rcases candidateRoute with
    ⟨_selected, setup, calculation, _scope⟩
  rcases calculation setup with ⟨_representation, tradeoff⟩
  exact ⟨rfl, rfl, rfl, tradeoff⟩

/--
The exact measurement setup, quantitative representations, tradeoff
calculation, and operational-scope interpretation form a satisfied constraint
that necessitates the selected apparatus tradeoff. No established or
nonvacuous terminal wrapper is consumed.
-/
theorem applicable_route_realizes_structural_operational_tradeoff_explanation
    {model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime}
    (applicable :
      context.OperationalErrorDisturbanceRouteApplicableAt model) :
    context.RouteStructuralOperationalTradeoffExplanationAt model := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext model) model
      model.selectedOperationalTradeoffStructuralConstraint
        model.selectedOperationalErrorDisturbanceTradeoffPhenomenon
          model.regime
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · exact
      context
        |>.selected_operational_tradeoff_constraint_necessitates_phenomenon
          model

/--
A realized paper derivation and the raw applicable measurement route explain
the selected apparatus tradeoff without consuming an established or
nonvacuous endpoint.
-/
theorem
    source_derivation_and_applicable_route_realize_structural_operational_tradeoff_explanation
    {model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (route : context.OperationalErrorDisturbanceRouteApplicableAt model) :
    context.SourceStructuralOperationalTradeoffExplanationAt model
      sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceStructuralExplanationContext model
      sourceDerivation derivationObtains)
    model
    (model.selectedOperationalErrorDisturbanceSourceConstraint
      sourceDerivation derivationObtains)
    model.selectedOperationalErrorDisturbanceTradeoffPhenomenon model.regime
  · exact
      ⟨rfl, rfl, rfl, sourceRealized, ⟨rfl, rfl, rfl, route⟩⟩
  · intro candidate satisfied
    exact
      context
        |>.selected_operational_tradeoff_constraint_necessitates_phenomenon
          model candidate satisfied.2.2.2.2

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem
    source_structural_operational_tradeoff_explanation_exposes_derivation
    {model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralOperationalTradeoffExplanationAt model
        sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
Forgetting paper-local derivation provenance retains the ordinary
apparatus-scoped tradeoff explanation.
-/
theorem
    source_structural_operational_tradeoff_explanation_entails_ordinary_explanation
    {model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralOperationalTradeoffExplanationAt model
        sourceDerivation derivationObtains) :
    context.RouteStructuralOperationalTradeoffExplanationAt model := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  have ordinarySatisfies := satisfied.2.2.2.2
  exact
    context.applicable_route_realizes_structural_operational_tradeoff_explanation
      ordinarySatisfies.2.2.2

/-- Structural explanation entails the exact selected operational tradeoff. -/
theorem structural_operational_tradeoff_explanation_entails_tradeoff
    {model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime}
    (explanation :
      context.RouteStructuralOperationalTradeoffExplanationAt model) :
    model.operationalTradeoffCalculatedAt
      model.error model.disturbance model.bound model.procedure model.apparatus
        model.system model.interactionInputState model.regime := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext model) model
        model.selectedOperationalErrorDisturbanceTradeoffPhenomenon
          model.regime explanation
  exact obtains.2.2.2

/-- Source-sensitive explanation entails the selected operational tradeoff. -/
theorem source_structural_operational_tradeoff_explanation_entails_tradeoff
    {model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.SourceStructuralOperationalTradeoffExplanationAt model
        sourceDerivation derivationObtains) :
    model.operationalTradeoffCalculatedAt
      model.error model.disturbance model.bound model.procedure model.apparatus
        model.system model.interactionInputState model.regime := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toSourceStructuralExplanationContext model
        sourceDerivation derivationObtains)
      model model.selectedOperationalErrorDisturbanceTradeoffPhenomenon
        model.regime explanation
  exact obtains.2.2.2

theorem established_result_exhibits_nonvacuous_operational_route
    {model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime}
    (established : context.EstablishedOperationalErrorDisturbanceAt model) :
    model.NonvacuousOperationalErrorDisturbanceAt :=
  established.2

theorem established_result_exposes_selected_semantics
    {model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime}
    (established : context.EstablishedOperationalErrorDisturbanceAt model) :
    context.SelectedOperationalErrorDisturbanceSemanticsAt model :=
  established.1

theorem established_result_exposes_complete_route
    {model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime}
    (established : context.EstablishedOperationalErrorDisturbanceAt model) :
    context.OperationalErrorDisturbanceRouteApplicableAt model := by
  rcases established.2 with
    ⟨valid, prepared, inputBridge, performed, measured, disturbed,
      errorRepresentation, disturbanceRepresentation, tradeoff, scope,
      notDispersion⟩
  have setup : context.SelectedOperationalMeasurementSetupAt model :=
    ⟨valid, prepared, inputBridge, performed, measured, disturbed⟩
  have calculation : context.OperationalTradeoffCalculationAt model :=
    fun _setup =>
      ⟨⟨errorRepresentation, disturbanceRepresentation⟩, tradeoff⟩
  exact
    ⟨established.1, setup, calculation,
      fun _result => ⟨scope, notDispersion⟩⟩

theorem established_result_exposes_selected_measurement_setup
    {model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime}
    (established : context.EstablishedOperationalErrorDisturbanceAt model) :
    context.SelectedOperationalMeasurementSetupAt model :=
  (context.established_result_exposes_complete_route established).2.1

theorem established_result_exposes_error_disturbance_and_tradeoff
    {model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime}
    (established : context.EstablishedOperationalErrorDisturbanceAt model) :
    model.ErrorDisturbanceRepresentation ∧
      model.operationalTradeoffCalculatedAt
        model.error model.disturbance model.bound model.procedure
          model.apparatus model.system model.interactionInputState
            model.regime :=
  by
    rcases established.2 with
      ⟨_valid, _prepared, _inputBridge, _performed, _measured, _disturbed,
        errorRepresentation, disturbanceRepresentation, tradeoff, _scope,
        _notDispersion⟩
    exact ⟨⟨errorRepresentation, disturbanceRepresentation⟩, tradeoff⟩

theorem established_result_retains_operational_scope
    {model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime}
    (established : context.EstablishedOperationalErrorDisturbanceAt model) :
    model.operationalScopeRetainedAt
          model.procedure model.apparatus model.system model.regime ∧
      ¬model.identifiedWithPreparedStateDispersionAt
        model.error model.disturbance model.preparedState model.regime :=
  by
    rcases established.2 with
      ⟨_valid, _prepared, _inputBridge, _performed, _measured, _disturbed,
        _errorRepresentation, _disturbanceRepresentation, _tradeoff, scope,
        notDispersion⟩
    exact ⟨scope, notDispersion⟩

theorem established_result_realizes_every_shared_claim
    {model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime}
    (established : context.EstablishedOperationalErrorDisturbanceAt model) :
    ∀ claim, context.SharedClaimHoldsAt model claim := by
  rcases established.2 with
    ⟨valid, prepared, inputBridge, performed, measured, disturbed,
      errorRepresentation, disturbanceRepresentation, tradeoff, scope,
      notDispersion⟩
  have setup : context.SelectedOperationalMeasurementSetupAt model :=
    ⟨valid, prepared, inputBridge, performed, measured, disturbed⟩
  have calculation : context.OperationalTradeoffCalculationAt model :=
    fun _setup =>
      ⟨⟨errorRepresentation, disturbanceRepresentation⟩, tradeoff⟩
  have scopeInterpretation : context.OperationalScopeInterpretationAt model :=
    fun _result => ⟨scope, notDispersion⟩
  intro claim
  cases claim with
  | selectedOperationalSemantics => exact established.1
  | selectedMeasurementSetup => exact setup
  | preparationSuppliesInteractionInput => exact inputBridge
  | errorRepresentation => exact errorRepresentation
  | disturbanceRepresentation => exact disturbanceRepresentation
  | operationalTradeoffCalculation => exact calculation
  | quantitativeOperationalTradeoff => exact tradeoff
  | qualifiedOperationalScope => exact scope
  | preparedStateDispersionIdentificationExcluded => exact notDispersion
  | routeApplicable =>
      exact ⟨established.1, setup, calculation, scopeInterpretation⟩
  | establishedOperationalErrorDisturbance => exact established

theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : OperationalErrorDisturbanceInterpretation
      Theory World Description System State Preparation Intervention Procedure
        Apparatus Observable Record Error Disturbance Bound Regime)
    {theory : Theory} {world : World}
    {model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime}
    (selected : context.SelectedOperationalErrorDisturbanceSemanticsAt model)
    (setup : context.SelectedOperationalMeasurementSetupAt model)
    (theoryUse :
      interpretation.theoryUsesOperationalErrorDisturbanceModel theory model)
    (worldRepresentation :
      interpretation.operationalErrorDisturbanceModelRepresentsWorld
        model world)
    (theoryTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim ->
          interpretation.theoryClaim theory model claim)
    (worldTransfer :
      ∀ claim,
        context.SharedClaimHoldsAt model claim ->
          interpretation.physicalClaim world model claim) :
    context.TheoryModelGroundingAt interpretation theory world model := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory
        model (measurementTheoryAt theory model) () ∧
      semantics.ModelConclusionsAreWorldSound
        model (measurementWorldAt world model) ()
  constructor
  · constructor
    · exact ⟨rfl, selected, setup, theoryUse⟩
    · intro claim modelClaim
      exact ⟨theoryUse, theoryTransfer claim modelClaim⟩
  · constructor
    · exact ⟨rfl, selected, setup, worldRepresentation⟩
    · intro claim modelClaim
      exact ⟨worldRepresentation, worldTransfer claim modelClaim⟩

theorem established_result_and_grounding_establish_grounded_result
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : OperationalErrorDisturbanceInterpretation
      Theory World Description System State Preparation Intervention Procedure
        Apparatus Observable Record Error Disturbance Bound Regime)
    {theory : Theory} {world : World}
    {model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime}
    (established : context.EstablishedOperationalErrorDisturbanceAt model)
    (grounding : context.TheoryModelGroundingAt
      interpretation theory world model) :
    context.TheoryModelGroundedOperationalErrorDisturbanceAt
      interpretation theory world model :=
  ⟨established, grounding⟩

theorem grounded_result_exposes_complete_technical_route
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation : OperationalErrorDisturbanceInterpretation
      Theory World Description System State Preparation Intervention Procedure
        Apparatus Observable Record Error Disturbance Bound Regime}
    {theory : Theory} {world : World}
    {model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime}
    (grounded : context.TheoryModelGroundedOperationalErrorDisturbanceAt
      interpretation theory world model) :
    context.OperationalErrorDisturbanceRouteApplicableAt model :=
  context.established_result_exposes_complete_route grounded.1

theorem grounded_result_exposes_theory_and_world_bridges
    {Theory : Type uTheory} {World : Type uWorld}
    {interpretation : OperationalErrorDisturbanceInterpretation
      Theory World Description System State Preparation Intervention Procedure
        Apparatus Observable Record Error Disturbance Bound Regime}
    {theory : Theory} {world : World}
    {model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime}
    (grounded : context.TheoryModelGroundedOperationalErrorDisturbanceAt
      interpretation theory world model) :
    context.TheoryModelGroundingAt interpretation theory world model :=
  grounded.2

theorem grounded_result_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory} {World : Type uWorld}
    (interpretation : OperationalErrorDisturbanceInterpretation
      Theory World Description System State Preparation Intervention Procedure
        Apparatus Observable Record Error Disturbance Bound Regime)
    {theory : Theory} {world : World}
    {model : OperationalErrorDisturbanceModel
      Description System State Preparation Intervention Procedure Apparatus
        Observable Record Error Disturbance Bound Regime}
    (grounded : context.TheoryModelGroundedOperationalErrorDisturbanceAt
      interpretation theory world model) :
    ∀ claim,
      (context.toTheoryModelContext interpretation).theoryEntails
          (measurementTheoryAt theory model) claim () ∧
        (context.toTheoryModelContext interpretation).trueIn
          (measurementWorldAt world model) claim () := by
  intro claim
  have modelClaim :=
    context.established_result_realizes_every_shared_claim grounded.1 claim
  exact
    ⟨grounded.2.1.2 claim modelClaim,
      grounded.2.2.2 claim modelClaim⟩

namespace Countermodels

def unbridgedInteractionInputContext :
    OperationalErrorDisturbanceContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedPreparedState := ()
  selectedInteractionInputState := ()
  selectedPostState := ()
  selectedPreparation := ()
  selectedIntervention := ()
  selectedProcedure := ()
  selectedApparatus := ()
  selectedMeasuredObservable := ()
  selectedDisturbedObservable := ()
  selectedRecord := ()
  selectedError := ()
  selectedDisturbance := ()
  selectedBound := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  preparesAt := fun _ _ _ _ => True
  preparationSuppliesInteractionInputAt := fun _ _ _ _ _ => False
  performsAt := fun _ _ _ _ _ _ _ _ => True
  measuredObservableSelectedAt := fun _ _ _ => True
  disturbedObservableSelectedAt := fun _ _ _ => True
  errorRepresentsOutputDeviationAt := fun _ _ _ _ _ _ => True
  disturbanceRepresentsObservableChangeAt := fun _ _ _ _ _ => True
  operationalTradeoffCalculatedAt := fun _ _ _ _ _ _ _ _ => True
  operationalScopeRetainedAt := fun _ _ _ _ => True
  identifiedWithPreparedStateDispersionAt := fun _ _ _ _ => False

def unbridgedInteractionInputModel :=
  unbridgedInteractionInputContext.selectedModel

/--
Preparing an object state and running an apparatus on some input do not by
themselves identify that input with the prepared state, or with a composite
state built from it.  A paper must supply that bridge.
-/
theorem preparation_and_performance_do_not_supply_interaction_input_bridge :
    unbridgedInteractionInputModel.preparesAt
        unbridgedInteractionInputModel.preparation
          unbridgedInteractionInputModel.system
            unbridgedInteractionInputModel.preparedState
              unbridgedInteractionInputModel.regime ∧
      unbridgedInteractionInputModel.performsAt
        unbridgedInteractionInputModel.procedure
          unbridgedInteractionInputModel.apparatus
            unbridgedInteractionInputModel.intervention
              unbridgedInteractionInputModel.system
                unbridgedInteractionInputModel.interactionInputState
                  unbridgedInteractionInputModel.postState
                    unbridgedInteractionInputModel.record
                      unbridgedInteractionInputModel.regime ∧
        (¬unbridgedInteractionInputModel.preparationSuppliesInteractionInputAt
          unbridgedInteractionInputModel.preparation
            unbridgedInteractionInputModel.system
              unbridgedInteractionInputModel.preparedState
                unbridgedInteractionInputModel.interactionInputState
                  unbridgedInteractionInputModel.regime) ∧
          ¬unbridgedInteractionInputContext.SelectedOperationalMeasurementSetupAt
            unbridgedInteractionInputModel := by
  simp [unbridgedInteractionInputContext, unbridgedInteractionInputModel,
    SelectedOperationalMeasurementSetupAt,
    OperationalErrorDisturbanceModel.SelectedOperationalMeasurementSetup,
    selectedModel, modelAt]

/--
A declared apparatus tradeoff does not structurally explain itself when the
preparation is not connected to the state on which the apparatus acts.
-/
theorem tradeoff_without_input_bridge_does_not_explain_itself :
    (unbridgedInteractionInputContext.toStructuralExplanationContext
      unbridgedInteractionInputModel).phenomenonObtains
        unbridgedInteractionInputModel
          (unbridgedInteractionInputModel
            |>.selectedOperationalErrorDisturbanceTradeoffPhenomenon)
        unbridgedInteractionInputModel.regime ∧
      ¬(unbridgedInteractionInputContext
        |>.OperationalErrorDisturbanceRouteApplicableAt
          unbridgedInteractionInputModel) ∧
        ¬(unbridgedInteractionInputContext
          |>.RouteStructuralOperationalTradeoffExplanationAt
            unbridgedInteractionInputModel) := by
  have phenomenon :
      (unbridgedInteractionInputContext.toStructuralExplanationContext
        unbridgedInteractionInputModel).phenomenonObtains
          unbridgedInteractionInputModel
            (unbridgedInteractionInputModel
              |>.selectedOperationalErrorDisturbanceTradeoffPhenomenon)
          unbridgedInteractionInputModel.regime := by
    exact ⟨rfl, rfl, rfl, trivial⟩
  have noRoute :
      ¬(unbridgedInteractionInputContext
        |>.OperationalErrorDisturbanceRouteApplicableAt
          unbridgedInteractionInputModel) := by
    intro route
    exact route.2.1.2.2.1
  have noExplanation :
      ¬(unbridgedInteractionInputContext
        |>.RouteStructuralOperationalTradeoffExplanationAt
          unbridgedInteractionInputModel) := by
    intro explanation
    rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
    exact noRoute satisfied.2.2.2
  exact ⟨phenomenon, noRoute, noExplanation⟩

def performedWithoutQuantificationContext :
    OperationalErrorDisturbanceContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedPreparedState := ()
  selectedInteractionInputState := ()
  selectedPostState := ()
  selectedPreparation := ()
  selectedIntervention := ()
  selectedProcedure := ()
  selectedApparatus := ()
  selectedMeasuredObservable := ()
  selectedDisturbedObservable := ()
  selectedRecord := ()
  selectedError := ()
  selectedDisturbance := ()
  selectedBound := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  preparesAt := fun _ _ _ _ => True
  preparationSuppliesInteractionInputAt := fun _ _ _ _ _ => True
  performsAt := fun _ _ _ _ _ _ _ _ => True
  measuredObservableSelectedAt := fun _ _ _ => True
  disturbedObservableSelectedAt := fun _ _ _ => True
  errorRepresentsOutputDeviationAt := fun _ _ _ _ _ _ => False
  disturbanceRepresentsObservableChangeAt := fun _ _ _ _ _ => False
  operationalTradeoffCalculatedAt := fun _ _ _ _ _ _ _ _ => False
  operationalScopeRetainedAt := fun _ _ _ _ => True
  identifiedWithPreparedStateDispersionAt := fun _ _ _ _ => False

def performedWithoutQuantificationModel :=
  performedWithoutQuantificationContext.selectedModel

theorem performed_measurement_does_not_supply_quantitative_representations :
    (performedWithoutQuantificationContext
      |>.SelectedOperationalMeasurementSetupAt
        performedWithoutQuantificationModel) ∧
      ¬performedWithoutQuantificationModel.ErrorDisturbanceRepresentation := by
  simp [performedWithoutQuantificationContext,
    performedWithoutQuantificationModel,
    SelectedOperationalMeasurementSetupAt,
    OperationalErrorDisturbanceModel.SelectedOperationalMeasurementSetup,
    OperationalErrorDisturbanceModel.ErrorDisturbanceRepresentation,
    selectedModel, modelAt]

def representedWithoutTradeoffContext :
    OperationalErrorDisturbanceContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedPreparedState := ()
  selectedInteractionInputState := ()
  selectedPostState := ()
  selectedPreparation := ()
  selectedIntervention := ()
  selectedProcedure := ()
  selectedApparatus := ()
  selectedMeasuredObservable := ()
  selectedDisturbedObservable := ()
  selectedRecord := ()
  selectedError := ()
  selectedDisturbance := ()
  selectedBound := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  preparesAt := fun _ _ _ _ => True
  preparationSuppliesInteractionInputAt := fun _ _ _ _ _ => True
  performsAt := fun _ _ _ _ _ _ _ _ => True
  measuredObservableSelectedAt := fun _ _ _ => True
  disturbedObservableSelectedAt := fun _ _ _ => True
  errorRepresentsOutputDeviationAt := fun _ _ _ _ _ _ => True
  disturbanceRepresentsObservableChangeAt := fun _ _ _ _ _ => True
  operationalTradeoffCalculatedAt := fun _ _ _ _ _ _ _ _ => False
  operationalScopeRetainedAt := fun _ _ _ _ => True
  identifiedWithPreparedStateDispersionAt := fun _ _ _ _ => False

def representedWithoutTradeoffModel :=
  representedWithoutTradeoffContext.selectedModel

theorem error_and_disturbance_representations_do_not_supply_tradeoff :
    representedWithoutTradeoffModel.ErrorDisturbanceRepresentation ∧
      ¬representedWithoutTradeoffContext.OperationalTradeoffCalculationAt
        representedWithoutTradeoffModel := by
  simp [representedWithoutTradeoffContext, representedWithoutTradeoffModel,
    OperationalTradeoffCalculationAt,
    OperationalErrorDisturbanceModel.SelectedOperationalMeasurementSetup,
    OperationalErrorDisturbanceModel.ErrorDisturbanceRepresentation,
    OperationalErrorDisturbanceModel.OperationalTradeoffCalculation,
    selectedModel, modelAt]

def completedContext :
    OperationalErrorDisturbanceContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedPreparedState := ()
  selectedInteractionInputState := ()
  selectedPostState := ()
  selectedPreparation := ()
  selectedIntervention := ()
  selectedProcedure := ()
  selectedApparatus := ()
  selectedMeasuredObservable := ()
  selectedDisturbedObservable := ()
  selectedRecord := ()
  selectedError := ()
  selectedDisturbance := ()
  selectedBound := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => True }
  preparesAt := fun _ _ _ _ => True
  preparationSuppliesInteractionInputAt := fun _ _ _ _ _ => True
  performsAt := fun _ _ _ _ _ _ _ _ => True
  measuredObservableSelectedAt := fun _ _ _ => True
  disturbedObservableSelectedAt := fun _ _ _ => True
  errorRepresentsOutputDeviationAt := fun _ _ _ _ _ _ => True
  disturbanceRepresentsObservableChangeAt := fun _ _ _ _ _ => True
  operationalTradeoffCalculatedAt := fun _ _ _ _ _ _ _ _ => True
  operationalScopeRetainedAt := fun _ _ _ _ => True
  identifiedWithPreparedStateDispersionAt := fun _ _ _ _ => False

def completedModel := completedContext.selectedModel

def completedRoute :
    completedContext.OperationalErrorDisturbanceRouteApplicableAt
      completedModel :=
  ⟨rfl,
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩,
    fun _ => ⟨⟨trivial, trivial⟩, trivial⟩,
    fun _ => ⟨trivial, fun impossible => impossible⟩⟩

def completedResult :
    completedContext.EstablishedOperationalErrorDisturbanceAt completedModel :=
  completedContext.applicable_route_establishes_operational_error_disturbance
    completedRoute

inductive OperationalDescription where
  | objectProbeMeasurement
  | controlMeasurement

inductive OperationalSystem where
  | object
  | controlObject

inductive OperationalState where
  | preparedObject
  | objectProbeInput
  | disturbedOutput
  | controlPrepared
  | controlInput
  | controlOutput

inductive OperationalPreparation where
  | objectPreparation
  | controlPreparation

inductive OperationalIntervention where
  | measurementCoupling
  | controlCoupling

inductive OperationalProcedure where
  | positionReadout
  | controlReadout

inductive OperationalApparatus where
  | probe
  | controlProbe

inductive OperationalObservable where
  | position
  | momentum
  | controlPosition
  | controlMomentum

inductive OperationalRecord where
  | pointer
  | controlPointer

inductive OperationalErrorValue where
  | positionError
  | controlError

inductive OperationalDisturbanceValue where
  | momentumDisturbance
  | controlDisturbance

inductive OperationalBound where
  | apparatusTradeoff
  | controlBound

inductive OperationalRegime where
  | selected
  | control

def physicalOperationalDisturbanceContext :
    OperationalErrorDisturbanceContext
      OperationalDescription OperationalSystem OperationalState
        OperationalPreparation OperationalIntervention OperationalProcedure
          OperationalApparatus OperationalObservable OperationalRecord
            OperationalErrorValue OperationalDisturbanceValue OperationalBound
              OperationalRegime where
  selectedDescription := .objectProbeMeasurement
  selectedSystem := .object
  selectedPreparedState := .preparedObject
  selectedInteractionInputState := .objectProbeInput
  selectedPostState := .disturbedOutput
  selectedPreparation := .objectPreparation
  selectedIntervention := .measurementCoupling
  selectedProcedure := .positionReadout
  selectedApparatus := .probe
  selectedMeasuredObservable := .position
  selectedDisturbedObservable := .momentum
  selectedRecord := .pointer
  selectedError := .positionError
  selectedDisturbance := .momentumDisturbance
  selectedBound := .apparatusTradeoff
  selectedRegime := .selected
  validity.validAt
    | .objectProbeMeasurement, .selected => True
    | .controlMeasurement, .control => True
    | _, _ => False
  preparesAt
    | .objectPreparation, .object, .preparedObject, .selected => True
    | .controlPreparation, .controlObject, .controlPrepared, .control => True
    | _, _, _, _ => False
  preparationSuppliesInteractionInputAt
    | .objectPreparation, .object, .preparedObject,
        .objectProbeInput, .selected => True
    | .controlPreparation, .controlObject, .controlPrepared,
        .controlInput, .control => True
    | _, _, _, _, _ => False
  performsAt
    | .positionReadout, .probe, .measurementCoupling, .object,
        .objectProbeInput, .disturbedOutput, .pointer, .selected => True
    | .controlReadout, .controlProbe, .controlCoupling, .controlObject,
        .controlInput, .controlOutput, .controlPointer, .control => True
    | _, _, _, _, _, _, _, _ => False
  measuredObservableSelectedAt
    | .position, .object, .selected => True
    | .controlPosition, .controlObject, .control => True
    | _, _, _ => False
  disturbedObservableSelectedAt
    | .momentum, .object, .selected => True
    | .controlMomentum, .controlObject, .control => True
    | _, _, _ => False
  errorRepresentsOutputDeviationAt
    | .positionError, .position, .positionReadout, .probe,
        .objectProbeInput, .selected => True
    | .controlError, .controlPosition, .controlReadout, .controlProbe,
        .controlInput, .control => True
    | _, _, _, _, _, _ => False
  disturbanceRepresentsObservableChangeAt
    | .momentumDisturbance, .momentum, .measurementCoupling,
        .objectProbeInput, .selected => True
    | .controlDisturbance, .controlMomentum, .controlCoupling,
        .controlInput, .control => True
    | _, _, _, _, _ => False
  operationalTradeoffCalculatedAt
    | .positionError, .momentumDisturbance, .apparatusTradeoff,
        .positionReadout, .probe, .object, .objectProbeInput, .selected => True
    | .controlError, .controlDisturbance, .controlBound,
        .controlReadout, .controlProbe, .controlObject, .controlInput,
          .control => True
    | _, _, _, _, _, _, _, _ => False
  operationalScopeRetainedAt
    | .positionReadout, .probe, .object, .selected => True
    | .controlReadout, .controlProbe, .controlObject, .control => True
    | _, _, _, _ => False
  identifiedWithPreparedStateDispersionAt := fun _ _ _ _ => False

def physicalOperationalDisturbanceModel :=
  physicalOperationalDisturbanceContext.selectedModel

def operationalPreparationWithoutInputBridge :=
  { physicalOperationalDisturbanceContext with
      preparationSuppliesInteractionInputAt :=
        fun
          | .controlPreparation, .controlObject, .controlPrepared,
              .controlInput, .control => True
          | _, _, _, _, _ => False }

def operationalPreparationWithoutInputBridgeModel :=
  operationalPreparationWithoutInputBridge.selectedModel

def representedOperationalMeasurementWithoutTradeoff :=
  { physicalOperationalDisturbanceContext with
      operationalTradeoffCalculatedAt :=
        fun
          | .controlError, .controlDisturbance, .controlBound,
              .controlReadout, .controlProbe, .controlObject, .controlInput,
                .control => True
          | _, _, _, _, _, _, _, _ => False }

def representedOperationalMeasurementWithoutTradeoffModel :=
  representedOperationalMeasurementWithoutTradeoff.selectedModel

def operationalDisturbanceControlContext :
    OperationalErrorDisturbanceContext
      OperationalDescription OperationalSystem OperationalState
        OperationalPreparation OperationalIntervention OperationalProcedure
          OperationalApparatus OperationalObservable OperationalRecord
            OperationalErrorValue OperationalDisturbanceValue OperationalBound
              OperationalRegime :=
  { physicalOperationalDisturbanceContext with
      selectedDescription := .controlMeasurement
      selectedSystem := .controlObject
      selectedPreparedState := .controlPrepared
      selectedInteractionInputState := .controlInput
      selectedPostState := .controlOutput
      selectedPreparation := .controlPreparation
      selectedIntervention := .controlCoupling
      selectedProcedure := .controlReadout
      selectedApparatus := .controlProbe
      selectedMeasuredObservable := .controlPosition
      selectedDisturbedObservable := .controlMomentum
      selectedRecord := .controlPointer
      selectedError := .controlError
      selectedDisturbance := .controlDisturbance
      selectedBound := .controlBound
      selectedRegime := .control }

def operationalDisturbanceControlModel :=
  operationalDisturbanceControlContext.selectedModel

theorem operational_disturbance_distinguishes_states_observables_apparatus_and_controls :
    physicalOperationalDisturbanceModel.preparedState ≠
        physicalOperationalDisturbanceModel.interactionInputState ∧
      physicalOperationalDisturbanceModel.interactionInputState ≠
          physicalOperationalDisturbanceModel.postState ∧
        physicalOperationalDisturbanceModel.measuredObservable ≠
            physicalOperationalDisturbanceModel.disturbedObservable ∧
          operationalPreparationWithoutInputBridgeModel.preparesAt
              .objectPreparation .object .preparedObject .selected ∧
            operationalPreparationWithoutInputBridgeModel.performsAt
                .positionReadout .probe .measurementCoupling .object
                  .objectProbeInput .disturbedOutput .pointer .selected ∧
              ¬operationalPreparationWithoutInputBridgeModel.preparationSuppliesInteractionInputAt
                    .objectPreparation .object .preparedObject
                      .objectProbeInput .selected ∧
                representedOperationalMeasurementWithoutTradeoffModel.ErrorDisturbanceRepresentation ∧
                  ¬representedOperationalMeasurementWithoutTradeoff.OperationalTradeoffCalculationAt
                        representedOperationalMeasurementWithoutTradeoffModel ∧
                    ¬physicalOperationalDisturbanceModel.identifiedWithPreparedStateDispersionAt
                          .positionError .momentumDisturbance .preparedObject
                            .selected ∧
                      physicalOperationalDisturbanceContext.EstablishedOperationalErrorDisturbanceAt
                            physicalOperationalDisturbanceModel ∧
                        operationalDisturbanceControlContext.EstablishedOperationalErrorDisturbanceAt
                              operationalDisturbanceControlModel := by
  simp [physicalOperationalDisturbanceModel,
    physicalOperationalDisturbanceContext,
    operationalPreparationWithoutInputBridge,
    operationalPreparationWithoutInputBridgeModel,
    representedOperationalMeasurementWithoutTradeoff,
    representedOperationalMeasurementWithoutTradeoffModel,
    operationalDisturbanceControlContext, operationalDisturbanceControlModel,
    OperationalErrorDisturbanceContext.EstablishedOperationalErrorDisturbanceAt,
    OperationalErrorDisturbanceContext.SelectedOperationalErrorDisturbanceSemanticsAt,
    OperationalErrorDisturbanceContext.OperationalTradeoffCalculationAt,
    OperationalErrorDisturbanceModel.SelectedOperationalMeasurementSetup,
    OperationalErrorDisturbanceModel.ErrorDisturbanceRepresentation,
    OperationalErrorDisturbanceModel.OperationalTradeoffCalculation,
    OperationalErrorDisturbanceModel.NonvacuousOperationalErrorDisturbanceAt,
    selectedModel, modelAt]

/--
A completed operational tradeoff and its full shared route do not manufacture
a paper-local derivation. Heisenberg's corrected microscope route and Ozawa's
system-probe operator route therefore remain source-distinct even when they
realize the same apparatus-level contract.
-/
theorem
    completed_tradeoff_and_route_without_source_derivation_have_no_source_structural_explanation :
    completedContext.EstablishedOperationalErrorDisturbanceAt completedModel ∧
      completedContext.OperationalErrorDisturbanceRouteApplicableAt
          completedModel ∧
        ((completedContext.toSourceStructuralExplanationContext
            completedModel () (fun _ : Unit => False))
          |>.phenomenonObtains completedModel
            completedModel.selectedOperationalErrorDisturbanceTradeoffPhenomenon
              completedModel.regime) ∧
          ¬(completedContext.SourceStructuralOperationalTradeoffExplanationAt
            completedModel () (fun _ : Unit => False)) := by
  have phenomenon :
      (completedContext.toSourceStructuralExplanationContext
          completedModel () (fun _ : Unit => False))
        |>.phenomenonObtains completedModel
          completedModel.selectedOperationalErrorDisturbanceTradeoffPhenomenon
            completedModel.regime :=
    completedContext
      |>.selected_operational_tradeoff_constraint_necessitates_phenomenon
        completedModel completedModel
          ⟨rfl, rfl, rfl, completedRoute⟩
  refine ⟨completedResult, completedRoute, phenomenon, ?_⟩
  intro explanation
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/--
A complete apparatus calculation whose error and disturbance are nevertheless
identified with prepared-state dispersion lies outside the shared operational
scope.
-/
def dispersionMisidentifiedTradeoffContext :
    OperationalErrorDisturbanceContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit :=
  { completedContext with
    identifiedWithPreparedStateDispersionAt := fun _ _ _ _ => True }

def dispersionMisidentifiedTradeoffModel :=
  dispersionMisidentifiedTradeoffContext.selectedModel

/--
The selected setup, representations, and quantitative tradeoff can all obtain
while the required operational/non-dispersion scope and hence the structural
explanation fail.
-/
theorem dispersion_misidentified_tradeoff_does_not_realize_structural_explanation :
    dispersionMisidentifiedTradeoffContext.SelectedOperationalMeasurementSetupAt
        dispersionMisidentifiedTradeoffModel ∧
      dispersionMisidentifiedTradeoffModel.ErrorDisturbanceRepresentation ∧
        dispersionMisidentifiedTradeoffModel.operationalTradeoffCalculatedAt
            dispersionMisidentifiedTradeoffModel.error
            dispersionMisidentifiedTradeoffModel.disturbance
            dispersionMisidentifiedTradeoffModel.bound
            dispersionMisidentifiedTradeoffModel.procedure
            dispersionMisidentifiedTradeoffModel.apparatus
            dispersionMisidentifiedTradeoffModel.system
            dispersionMisidentifiedTradeoffModel.interactionInputState
            dispersionMisidentifiedTradeoffModel.regime ∧
          (dispersionMisidentifiedTradeoffModel
            |>.identifiedWithPreparedStateDispersionAt
              dispersionMisidentifiedTradeoffModel.error
              dispersionMisidentifiedTradeoffModel.disturbance
              dispersionMisidentifiedTradeoffModel.preparedState
              dispersionMisidentifiedTradeoffModel.regime) ∧
            (dispersionMisidentifiedTradeoffContext.toStructuralExplanationContext
              dispersionMisidentifiedTradeoffModel).phenomenonObtains
                dispersionMisidentifiedTradeoffModel
                  (dispersionMisidentifiedTradeoffModel
                    |>.selectedOperationalErrorDisturbanceTradeoffPhenomenon)
                dispersionMisidentifiedTradeoffModel.regime ∧
              ¬(dispersionMisidentifiedTradeoffContext
                |>.OperationalErrorDisturbanceRouteApplicableAt
                  dispersionMisidentifiedTradeoffModel) ∧
                ¬(dispersionMisidentifiedTradeoffContext
                  |>.RouteStructuralOperationalTradeoffExplanationAt
                    dispersionMisidentifiedTradeoffModel) := by
  have setup :
      dispersionMisidentifiedTradeoffContext.SelectedOperationalMeasurementSetupAt
        dispersionMisidentifiedTradeoffModel := by
    simp [dispersionMisidentifiedTradeoffContext,
      dispersionMisidentifiedTradeoffModel, completedContext,
      SelectedOperationalMeasurementSetupAt,
      OperationalErrorDisturbanceModel.SelectedOperationalMeasurementSetup,
      selectedModel, modelAt]
  have representation :
      dispersionMisidentifiedTradeoffModel.ErrorDisturbanceRepresentation := by
    simp [dispersionMisidentifiedTradeoffContext,
      dispersionMisidentifiedTradeoffModel, completedContext,
      OperationalErrorDisturbanceModel.ErrorDisturbanceRepresentation,
      selectedModel, modelAt]
  have tradeoff :
      dispersionMisidentifiedTradeoffModel.operationalTradeoffCalculatedAt
        dispersionMisidentifiedTradeoffModel.error
        dispersionMisidentifiedTradeoffModel.disturbance
        dispersionMisidentifiedTradeoffModel.bound
        dispersionMisidentifiedTradeoffModel.procedure
        dispersionMisidentifiedTradeoffModel.apparatus
        dispersionMisidentifiedTradeoffModel.system
        dispersionMisidentifiedTradeoffModel.interactionInputState
        dispersionMisidentifiedTradeoffModel.regime := by
    trivial
  have identified :
      (dispersionMisidentifiedTradeoffModel
        |>.identifiedWithPreparedStateDispersionAt
          dispersionMisidentifiedTradeoffModel.error
          dispersionMisidentifiedTradeoffModel.disturbance
          dispersionMisidentifiedTradeoffModel.preparedState
          dispersionMisidentifiedTradeoffModel.regime) := by
    trivial
  have phenomenon :
      (dispersionMisidentifiedTradeoffContext.toStructuralExplanationContext
        dispersionMisidentifiedTradeoffModel).phenomenonObtains
          dispersionMisidentifiedTradeoffModel
            (dispersionMisidentifiedTradeoffModel
              |>.selectedOperationalErrorDisturbanceTradeoffPhenomenon)
          dispersionMisidentifiedTradeoffModel.regime := by
    exact ⟨rfl, rfl, rfl, tradeoff⟩
  have noRoute :
      ¬(dispersionMisidentifiedTradeoffContext
        |>.OperationalErrorDisturbanceRouteApplicableAt
          dispersionMisidentifiedTradeoffModel) := by
    rintro ⟨_selected, routeSetup, calculation, scope⟩
    rcases calculation routeSetup with ⟨routeRepresentation, routeTradeoff⟩
    exact
      (scope
        ⟨routeSetup, calculation, routeRepresentation, routeTradeoff⟩).2
          identified
  have noExplanation :
      ¬(dispersionMisidentifiedTradeoffContext
        |>.RouteStructuralOperationalTradeoffExplanationAt
          dispersionMisidentifiedTradeoffModel) := by
    intro explanation
    rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
    exact noRoute satisfied.2.2.2
  exact
    ⟨setup, representation, tradeoff, identified, phenomenon, noRoute,
      noExplanation⟩

def allClaimsDeclaredTrue :
    OperationalErrorDisturbanceInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesOperationalErrorDisturbanceModel := fun _ _ => True
  operationalErrorDisturbanceModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def groundingWithoutRouteContext :
    OperationalErrorDisturbanceContext
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  selectedDescription := ()
  selectedSystem := ()
  selectedPreparedState := ()
  selectedInteractionInputState := ()
  selectedPostState := ()
  selectedPreparation := ()
  selectedIntervention := ()
  selectedProcedure := ()
  selectedApparatus := ()
  selectedMeasuredObservable := ()
  selectedDisturbedObservable := ()
  selectedRecord := ()
  selectedError := ()
  selectedDisturbance := ()
  selectedBound := ()
  selectedRegime := ()
  validity := { validAt := fun _ _ => False }
  preparesAt := fun _ _ _ _ => False
  preparationSuppliesInteractionInputAt := fun _ _ _ _ _ => False
  performsAt := fun _ _ _ _ _ _ _ _ => False
  measuredObservableSelectedAt := fun _ _ _ => False
  disturbedObservableSelectedAt := fun _ _ _ => False
  errorRepresentsOutputDeviationAt := fun _ _ _ _ _ _ => False
  disturbanceRepresentsObservableChangeAt := fun _ _ _ _ _ => False
  operationalTradeoffCalculatedAt := fun _ _ _ _ _ _ _ _ => False
  operationalScopeRetainedAt := fun _ _ _ _ => False
  identifiedWithPreparedStateDispersionAt := fun _ _ _ _ => False

def groundingWithoutRouteModel := groundingWithoutRouteContext.selectedModel

theorem
    implication_valued_calculation_and_scope_without_setup_are_not_directly_nonvacuous :
    groundingWithoutRouteContext.OperationalTradeoffCalculationAt
        groundingWithoutRouteModel ∧
      groundingWithoutRouteContext.OperationalScopeInterpretationAt
          groundingWithoutRouteModel ∧
        ¬groundingWithoutRouteModel.NonvacuousOperationalErrorDisturbanceAt := by
  simp [groundingWithoutRouteContext, groundingWithoutRouteModel,
    OperationalTradeoffCalculationAt, OperationalScopeInterpretationAt,
    OperationalErrorDisturbanceModel.OperationalTradeoffCalculation,
    OperationalErrorDisturbanceModel.OperationalScopeInterpretation,
    OperationalErrorDisturbanceModel.OperationalTradeoffResult,
    OperationalErrorDisturbanceModel.SelectedOperationalMeasurementSetup,
    OperationalErrorDisturbanceModel.NonvacuousOperationalErrorDisturbanceAt,
    selectedModel, modelAt]

def groundingWithoutQuantitativeOutputs :
    performedWithoutQuantificationContext.TheoryModelGroundingAt
      allClaimsDeclaredTrue () () performedWithoutQuantificationModel :=
  performedWithoutQuantificationContext
    |>.theory_model_inputs_establish_grounding
      allClaimsDeclaredTrue rfl
        performed_measurement_does_not_supply_quantitative_representations.1
          trivial trivial (fun _ _ => trivial) (fun _ _ => trivial)

theorem theory_model_grounding_requires_selected_measurement_setup :
    ¬groundingWithoutRouteContext.TheoryModelGroundingAt
      allClaimsDeclaredTrue () () groundingWithoutRouteModel := by
  intro grounding
  exact grounding.1.1.2.2.1.1

theorem theory_model_grounding_does_not_supply_quantitative_outputs :
    performedWithoutQuantificationContext.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () performedWithoutQuantificationModel ∧
      ¬performedWithoutQuantificationModel.ErrorDisturbanceRepresentation ∧
        ¬performedWithoutQuantificationModel.operationalTradeoffCalculatedAt
          performedWithoutQuantificationModel.error
            performedWithoutQuantificationModel.disturbance
              performedWithoutQuantificationModel.bound
                performedWithoutQuantificationModel.procedure
                  performedWithoutQuantificationModel.apparatus
                    performedWithoutQuantificationModel.system
                      performedWithoutQuantificationModel.interactionInputState
                        performedWithoutQuantificationModel.regime := by
  refine ⟨groundingWithoutQuantitativeOutputs,
    performed_measurement_does_not_supply_quantitative_representations.2, ?_⟩
  simp [performedWithoutQuantificationModel,
    performedWithoutQuantificationContext, selectedModel, modelAt]

theorem theory_model_grounding_does_not_supply_technical_route :
    performedWithoutQuantificationContext.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () performedWithoutQuantificationModel ∧
      ¬(performedWithoutQuantificationContext
        |>.OperationalErrorDisturbanceRouteApplicableAt
          performedWithoutQuantificationModel) := by
  refine ⟨groundingWithoutQuantitativeOutputs, ?_⟩
  intro route
  have representations := route.2.2.1 route.2.1
  exact
    performed_measurement_does_not_supply_quantitative_representations.2
      representations.1

def rejectingInterpretation :
    OperationalErrorDisturbanceInterpretation
      Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit Unit where
  theoryUsesOperationalErrorDisturbanceModel := fun _ _ => False
  operationalErrorDisturbanceModelRepresentsWorld := fun _ _ => False
  theoryClaim := fun _ _ _ => False
  physicalClaim := fun _ _ _ => False

theorem completed_technical_result_does_not_supply_grounding :
    completedContext.EstablishedOperationalErrorDisturbanceAt completedModel ∧
      ¬completedContext.TheoryModelGroundingAt
        rejectingInterpretation () () completedModel := by
  refine ⟨completedResult, ?_⟩
  intro grounding
  exact grounding.1.1.2.2.2

theorem theory_and_world_claims_do_not_reconstruct_tradeoff :
    performedWithoutQuantificationContext.TheoryModelGroundingAt
        allClaimsDeclaredTrue () () performedWithoutQuantificationModel ∧
      ¬performedWithoutQuantificationContext.OperationalTradeoffResultAt
        performedWithoutQuantificationModel := by
  refine ⟨groundingWithoutQuantitativeOutputs, ?_⟩
  simp [performedWithoutQuantificationContext,
    performedWithoutQuantificationModel,
    OperationalTradeoffResultAt,
    OperationalErrorDisturbanceModel.OperationalTradeoffResult,
    OperationalErrorDisturbanceModel.SelectedOperationalMeasurementSetup,
    selectedModel, modelAt]

namespace ModelSensitivity

def sensitivityContext :
    OperationalErrorDisturbanceContext
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool where
  selectedDescription := false
  selectedSystem := false
  selectedPreparedState := false
  selectedInteractionInputState := false
  selectedPostState := false
  selectedPreparation := false
  selectedIntervention := false
  selectedProcedure := false
  selectedApparatus := false
  selectedMeasuredObservable := false
  selectedDisturbedObservable := false
  selectedRecord := false
  selectedError := false
  selectedDisturbance := false
  selectedBound := false
  selectedRegime := false
  validity := { validAt := fun description regime =>
    description = false ∧ regime = false }
  preparesAt := fun preparation system state regime =>
    preparation = false ∧ system = false ∧ state = false ∧ regime = false
  preparationSuppliesInteractionInputAt :=
    fun preparation system prepared input regime =>
      preparation = false ∧ system = false ∧ prepared = false ∧
        input = false ∧ regime = false
  performsAt :=
    fun procedure apparatus intervention system input post record regime =>
      procedure = false ∧ apparatus = false ∧ intervention = false ∧
        system = false ∧ input = false ∧ post = false ∧ record = false ∧
          regime = false
  measuredObservableSelectedAt := fun observable system regime =>
    observable = false ∧ system = false ∧ regime = false
  disturbedObservableSelectedAt := fun observable system regime =>
    observable = false ∧ system = false ∧ regime = false
  errorRepresentsOutputDeviationAt :=
    fun error observable procedure apparatus state regime =>
      error = false ∧ observable = false ∧ procedure = false ∧
        apparatus = false ∧ state = false ∧ regime = false
  disturbanceRepresentsObservableChangeAt :=
    fun disturbance observable intervention state regime =>
      disturbance = false ∧ observable = false ∧ intervention = false ∧
        state = false ∧ regime = false
  operationalTradeoffCalculatedAt :=
    fun error disturbance bound procedure apparatus system state regime =>
      error = false ∧ disturbance = false ∧ bound = false ∧
        procedure = false ∧ apparatus = false ∧ system = false ∧
          state = false ∧ regime = false
  operationalScopeRetainedAt := fun procedure apparatus system regime =>
    procedure = false ∧ apparatus = false ∧ system = false ∧ regime = false
  identifiedWithPreparedStateDispersionAt :=
    fun _error _disturbance _state _regime => False

def sensitivityModel := sensitivityContext.selectedModel

theorem sensitivity_model_realizes_nonvacuous_operational_route :
    sensitivityContext.EstablishedOperationalErrorDisturbanceAt
        sensitivityModel ∧
      sensitivityModel.NonvacuousOperationalErrorDisturbanceAt := by
  have established :
      sensitivityContext.EstablishedOperationalErrorDisturbanceAt
        sensitivityModel := by
    simp [EstablishedOperationalErrorDisturbanceAt,
      SelectedOperationalErrorDisturbanceSemanticsAt,
      OperationalErrorDisturbanceModel.NonvacuousOperationalErrorDisturbanceAt,
      sensitivityModel, sensitivityContext, selectedModel, modelAt]
  exact
    ⟨established,
      sensitivityContext
        |>.established_result_exhibits_nonvacuous_operational_route
          established⟩

def changedDescriptionModel := { sensitivityModel with description := true }
def changedSystemModel := { sensitivityModel with system := true }
def changedPreparedStateModel := { sensitivityModel with preparedState := true }
def changedInteractionInputStateModel :=
  { sensitivityModel with interactionInputState := true }
def changedPostStateModel := { sensitivityModel with postState := true }
def changedPreparationModel := { sensitivityModel with preparation := true }
def changedInterventionModel := { sensitivityModel with intervention := true }
def changedProcedureModel := { sensitivityModel with procedure := true }
def changedApparatusModel := { sensitivityModel with apparatus := true }
def changedMeasuredObservableModel :=
  { sensitivityModel with measuredObservable := true }
def changedDisturbedObservableModel :=
  { sensitivityModel with disturbedObservable := true }
def changedRecordModel := { sensitivityModel with record := true }
def changedErrorModel := { sensitivityModel with error := true }
def changedDisturbanceModel := { sensitivityModel with disturbance := true }
def changedBoundModel := { sensitivityModel with bound := true }
def changedRegimeModel := { sensitivityModel with regime := true }

inductive SelectedIndex where
  | description
  | system
  | preparedState
  | interactionInputState
  | postState
  | preparation
  | intervention
  | procedure
  | apparatus
  | measuredObservable
  | disturbedObservable
  | record
  | error
  | disturbance
  | bound
  | regime
deriving DecidableEq, Repr

def mutateSelectedIndex : SelectedIndex ->
    OperationalErrorDisturbanceModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool
  | .description => changedDescriptionModel
  | .system => changedSystemModel
  | .preparedState => changedPreparedStateModel
  | .interactionInputState => changedInteractionInputStateModel
  | .postState => changedPostStateModel
  | .preparation => changedPreparationModel
  | .intervention => changedInterventionModel
  | .procedure => changedProcedureModel
  | .apparatus => changedApparatusModel
  | .measuredObservable => changedMeasuredObservableModel
  | .disturbedObservable => changedDisturbedObservableModel
  | .record => changedRecordModel
  | .error => changedErrorModel
  | .disturbance => changedDisturbanceModel
  | .bound => changedBoundModel
  | .regime => changedRegimeModel

theorem all_sixteen_selected_indices_are_observable :
    (¬sensitivityContext.SelectedOperationalErrorDisturbanceSemanticsAt
        changedDescriptionModel) ∧
      (¬sensitivityContext.SelectedOperationalErrorDisturbanceSemanticsAt
        changedSystemModel) ∧
        (¬sensitivityContext.SelectedOperationalErrorDisturbanceSemanticsAt
          changedPreparedStateModel) ∧
          (¬sensitivityContext.SelectedOperationalErrorDisturbanceSemanticsAt
            changedInteractionInputStateModel) ∧
            (¬sensitivityContext.SelectedOperationalErrorDisturbanceSemanticsAt
              changedPostStateModel) ∧
              (¬sensitivityContext.SelectedOperationalErrorDisturbanceSemanticsAt
                changedPreparationModel) ∧
                (¬sensitivityContext.SelectedOperationalErrorDisturbanceSemanticsAt
                  changedInterventionModel) ∧
                  (¬sensitivityContext.SelectedOperationalErrorDisturbanceSemanticsAt
                    changedProcedureModel) ∧
                    (¬sensitivityContext.SelectedOperationalErrorDisturbanceSemanticsAt
                      changedApparatusModel) ∧
                      (¬sensitivityContext.SelectedOperationalErrorDisturbanceSemanticsAt
                        changedMeasuredObservableModel) ∧
                        (¬sensitivityContext.SelectedOperationalErrorDisturbanceSemanticsAt
                          changedDisturbedObservableModel) ∧
                          (¬sensitivityContext.SelectedOperationalErrorDisturbanceSemanticsAt
                            changedRecordModel) ∧
                            (¬sensitivityContext.SelectedOperationalErrorDisturbanceSemanticsAt
                              changedErrorModel) ∧
                              (¬sensitivityContext.SelectedOperationalErrorDisturbanceSemanticsAt
                                changedDisturbanceModel) ∧
                                (¬sensitivityContext.SelectedOperationalErrorDisturbanceSemanticsAt
                                  changedBoundModel) ∧
                                  ¬sensitivityContext.SelectedOperationalErrorDisturbanceSemanticsAt
                                    changedRegimeModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed := congrArg (fun m => m.description) selected
    simp [changedDescriptionModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun m => m.system) selected
    simp [changedSystemModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun m => m.preparedState) selected
    simp [changedPreparedStateModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun m => m.interactionInputState) selected
    simp [changedInteractionInputStateModel, sensitivityModel,
      sensitivityContext, selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun m => m.postState) selected
    simp [changedPostStateModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun m => m.preparation) selected
    simp [changedPreparationModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun m => m.intervention) selected
    simp [changedInterventionModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun m => m.procedure) selected
    simp [changedProcedureModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun m => m.apparatus) selected
    simp [changedApparatusModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun m => m.measuredObservable) selected
    simp [changedMeasuredObservableModel, sensitivityModel,
      sensitivityContext, selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun m => m.disturbedObservable) selected
    simp [changedDisturbedObservableModel, sensitivityModel,
      sensitivityContext, selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun m => m.record) selected
    simp [changedRecordModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun m => m.error) selected
    simp [changedErrorModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun m => m.disturbance) selected
    simp [changedDisturbanceModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun m => m.bound) selected
    simp [changedBoundModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed
  · intro selected
    have changed := congrArg (fun m => m.regime) selected
    simp [changedRegimeModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt] at changed

private def PhysicallyDistinguishedBy
    (changed : OperationalErrorDisturbanceModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool)
    (observe : OperationalErrorDisturbanceModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool -> Prop) :
    Prop :=
  observe sensitivityModel ∧ ¬observe changed

/-- Every selected datum is consumed by a route-used physical predicate. -/
theorem selected_operational_data_are_semantically_active :
    PhysicallyDistinguishedBy changedDescriptionModel
        (fun model => model.validAt model.description model.regime) ∧
      PhysicallyDistinguishedBy changedSystemModel
        (fun model => model.preparesAt
          model.preparation model.system model.preparedState model.regime) ∧
      PhysicallyDistinguishedBy changedPreparedStateModel
        (fun model => model.preparesAt
          model.preparation model.system model.preparedState model.regime) ∧
      PhysicallyDistinguishedBy changedInteractionInputStateModel
        (fun model => model.performsAt
          model.procedure model.apparatus model.intervention model.system
            model.interactionInputState model.postState model.record
              model.regime) ∧
      PhysicallyDistinguishedBy changedPostStateModel
        (fun model => model.performsAt
          model.procedure model.apparatus model.intervention model.system
            model.interactionInputState model.postState model.record
              model.regime) ∧
      PhysicallyDistinguishedBy changedPreparationModel
        (fun model => model.preparesAt
          model.preparation model.system model.preparedState model.regime) ∧
      PhysicallyDistinguishedBy changedInterventionModel
        (fun model => model.disturbanceRepresentsObservableChangeAt
          model.disturbance model.disturbedObservable model.intervention
            model.interactionInputState model.regime) ∧
      PhysicallyDistinguishedBy changedProcedureModel
        (fun model => model.errorRepresentsOutputDeviationAt
          model.error model.measuredObservable model.procedure model.apparatus
            model.interactionInputState model.regime) ∧
      PhysicallyDistinguishedBy changedApparatusModel
        (fun model => model.errorRepresentsOutputDeviationAt
          model.error model.measuredObservable model.procedure model.apparatus
            model.interactionInputState model.regime) ∧
      PhysicallyDistinguishedBy changedMeasuredObservableModel
        (fun model => model.measuredObservableSelectedAt
          model.measuredObservable model.system model.regime) ∧
      PhysicallyDistinguishedBy changedDisturbedObservableModel
        (fun model => model.disturbedObservableSelectedAt
          model.disturbedObservable model.system model.regime) ∧
      PhysicallyDistinguishedBy changedRecordModel
        (fun model => model.performsAt
          model.procedure model.apparatus model.intervention model.system
            model.interactionInputState model.postState model.record
              model.regime) ∧
      PhysicallyDistinguishedBy changedErrorModel
        (fun model => model.operationalTradeoffCalculatedAt
          model.error model.disturbance model.bound model.procedure
            model.apparatus model.system model.interactionInputState
              model.regime) ∧
      PhysicallyDistinguishedBy changedDisturbanceModel
        (fun model => model.operationalTradeoffCalculatedAt
          model.error model.disturbance model.bound model.procedure
            model.apparatus model.system model.interactionInputState
              model.regime) ∧
      PhysicallyDistinguishedBy changedBoundModel
        (fun model => model.operationalTradeoffCalculatedAt
          model.error model.disturbance model.bound model.procedure
            model.apparatus model.system model.interactionInputState
              model.regime) ∧
      PhysicallyDistinguishedBy changedRegimeModel
        (fun model => model.validAt model.description model.regime) := by
  simp [PhysicallyDistinguishedBy, changedDescriptionModel,
    changedSystemModel, changedPreparedStateModel,
    changedInteractionInputStateModel, changedPostStateModel,
    changedPreparationModel, changedInterventionModel,
    changedProcedureModel, changedApparatusModel,
    changedMeasuredObservableModel, changedDisturbedObservableModel,
    changedRecordModel, changedErrorModel, changedDisturbanceModel,
    changedBoundModel, changedRegimeModel, sensitivityModel,
    sensitivityContext, selectedModel, modelAt]

def changedValidityModel :=
  { sensitivityModel with validAt := fun _ _ => False }
def changedPreparesModel :=
  { sensitivityModel with preparesAt := fun _ _ _ _ => False }
def changedInputBridgeModel :=
  { sensitivityModel with preparationSuppliesInteractionInputAt :=
      fun _ _ _ _ _ => False }
def changedPerformsModel :=
  { sensitivityModel with performsAt := fun _ _ _ _ _ _ _ _ => False }
def changedMeasuredSelectionModel :=
  { sensitivityModel with measuredObservableSelectedAt := fun _ _ _ => False }
def changedDisturbedSelectionModel :=
  { sensitivityModel with disturbedObservableSelectedAt :=
      fun _ _ _ => False }
def changedErrorRepresentationModel :=
  { sensitivityModel with errorRepresentsOutputDeviationAt :=
      fun _ _ _ _ _ _ => False }
def changedDisturbanceRepresentationModel :=
  { sensitivityModel with disturbanceRepresentsObservableChangeAt :=
      fun _ _ _ _ _ => False }
def changedTradeoffModel :=
  { sensitivityModel with operationalTradeoffCalculatedAt :=
      fun _ _ _ _ _ _ _ _ => False }
def changedScopeModel :=
  { sensitivityModel with operationalScopeRetainedAt :=
      fun _ _ _ _ => False }
def changedDispersionIdentificationModel :=
  { sensitivityModel with identifiedWithPreparedStateDispersionAt :=
      fun _ _ _ _ => True }

inductive RelationFamily where
  | validity
  | preparation
  | inputBridge
  | performance
  | measuredSelection
  | disturbedSelection
  | errorRepresentation
  | disturbanceRepresentation
  | tradeoff
  | scope
  | dispersionIdentification
deriving DecidableEq, Repr

def mutateRelation : RelationFamily ->
    OperationalErrorDisturbanceModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool
  | .validity => changedValidityModel
  | .preparation => changedPreparesModel
  | .inputBridge => changedInputBridgeModel
  | .performance => changedPerformsModel
  | .measuredSelection => changedMeasuredSelectionModel
  | .disturbedSelection => changedDisturbedSelectionModel
  | .errorRepresentation => changedErrorRepresentationModel
  | .disturbanceRepresentation => changedDisturbanceRepresentationModel
  | .tradeoff => changedTradeoffModel
  | .scope => changedScopeModel
  | .dispersionIdentification => changedDispersionIdentificationModel

private theorem changed_relation_breaks_selected_semantics
    (changed : OperationalErrorDisturbanceModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool)
    (observe : OperationalErrorDisturbanceModel
      Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool Bool -> Prop)
    (changedFalse : ¬observe changed)
    (selectedTrue :
      observe sensitivityContext.selectedModel) :
    ¬sensitivityContext.SelectedOperationalErrorDisturbanceSemanticsAt
      changed := by
  intro selected
  apply changedFalse
  rw [selected]
  exact selectedTrue

theorem all_eleven_relation_families_are_observable :
    ¬sensitivityContext.SelectedOperationalErrorDisturbanceSemanticsAt
        changedValidityModel ∧
      ¬sensitivityContext.SelectedOperationalErrorDisturbanceSemanticsAt
          changedPreparesModel ∧
        ¬sensitivityContext.SelectedOperationalErrorDisturbanceSemanticsAt
            changedInputBridgeModel ∧
          ¬sensitivityContext.SelectedOperationalErrorDisturbanceSemanticsAt
              changedPerformsModel ∧
            ¬sensitivityContext.SelectedOperationalErrorDisturbanceSemanticsAt
                changedMeasuredSelectionModel ∧
              ¬sensitivityContext.SelectedOperationalErrorDisturbanceSemanticsAt
                  changedDisturbedSelectionModel ∧
                ¬sensitivityContext.SelectedOperationalErrorDisturbanceSemanticsAt
                    changedErrorRepresentationModel ∧
                  ¬sensitivityContext.SelectedOperationalErrorDisturbanceSemanticsAt
                      changedDisturbanceRepresentationModel ∧
                    ¬sensitivityContext.SelectedOperationalErrorDisturbanceSemanticsAt
                        changedTradeoffModel ∧
                      ¬sensitivityContext.SelectedOperationalErrorDisturbanceSemanticsAt
                          changedScopeModel ∧
                        ¬sensitivityContext.SelectedOperationalErrorDisturbanceSemanticsAt
                          changedDispersionIdentificationModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply changed_relation_breaks_selected_semantics
      changedValidityModel (fun model => model.validAt false false)
    · simp [changedValidityModel, sensitivityModel, sensitivityContext,
        selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedPreparesModel (fun model => model.preparesAt false false false false)
    · simp [changedPreparesModel, sensitivityModel, sensitivityContext,
        selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedInputBridgeModel
        (fun model => model.preparationSuppliesInteractionInputAt
          false false false false false)
    · simp [changedInputBridgeModel, sensitivityModel, sensitivityContext,
        selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedPerformsModel
        (fun model => model.performsAt
          false false false false false false false false)
    · simp [changedPerformsModel, sensitivityModel, sensitivityContext,
        selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedMeasuredSelectionModel
        (fun model => model.measuredObservableSelectedAt false false false)
    · simp [changedMeasuredSelectionModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedDisturbedSelectionModel
        (fun model => model.disturbedObservableSelectedAt false false false)
    · simp [changedDisturbedSelectionModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedErrorRepresentationModel
        (fun model => model.errorRepresentsOutputDeviationAt
          false false false false false false)
    · simp [changedErrorRepresentationModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedDisturbanceRepresentationModel
        (fun model => model.disturbanceRepresentsObservableChangeAt
          false false false false false)
    · simp [changedDisturbanceRepresentationModel, sensitivityModel,
        sensitivityContext, selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedTradeoffModel
        (fun model => model.operationalTradeoffCalculatedAt
          false false false false false false false false)
    · simp [changedTradeoffModel, sensitivityModel, sensitivityContext,
        selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · apply changed_relation_breaks_selected_semantics
      changedScopeModel
        (fun model => model.operationalScopeRetainedAt
          false false false false)
    · simp [changedScopeModel, sensitivityModel, sensitivityContext,
        selectedModel, modelAt]
    · simp [sensitivityContext, selectedModel, modelAt]
  · intro selected
    have changed := congrArg
      (fun model => model.identifiedWithPreparedStateDispersionAt
        false false false false) selected
    simp [changedDispersionIdentificationModel, sensitivityModel,
      sensitivityContext, selectedModel, modelAt] at changed

theorem all_sixteen_selected_indices_change_route_used_semantics
    (index : SelectedIndex) :
    sensitivityModel.NonvacuousOperationalErrorDisturbanceAt ∧
      ¬(mutateSelectedIndex index).NonvacuousOperationalErrorDisturbanceAt := by
  refine
    ⟨sensitivity_model_realizes_nonvacuous_operational_route.2, ?_⟩
  cases index <;>
    simp [OperationalErrorDisturbanceModel.NonvacuousOperationalErrorDisturbanceAt,
      mutateSelectedIndex, changedDescriptionModel, changedSystemModel,
      changedPreparedStateModel, changedInteractionInputStateModel,
      changedPostStateModel, changedPreparationModel,
      changedInterventionModel, changedProcedureModel,
      changedApparatusModel, changedMeasuredObservableModel,
      changedDisturbedObservableModel, changedRecordModel,
      changedErrorModel, changedDisturbanceModel, changedBoundModel,
      changedRegimeModel, sensitivityModel, sensitivityContext,
      selectedModel, modelAt]

theorem all_eleven_relation_families_change_route_used_semantics
    (relation : RelationFamily) :
    sensitivityModel.NonvacuousOperationalErrorDisturbanceAt ∧
      ¬(mutateRelation relation).NonvacuousOperationalErrorDisturbanceAt := by
  refine
    ⟨sensitivity_model_realizes_nonvacuous_operational_route.2, ?_⟩
  cases relation <;>
    simp [OperationalErrorDisturbanceModel.NonvacuousOperationalErrorDisturbanceAt,
      mutateRelation, changedValidityModel, changedPreparesModel,
      changedInputBridgeModel, changedPerformsModel,
      changedMeasuredSelectionModel,
      changedDisturbedSelectionModel, changedErrorRepresentationModel,
      changedDisturbanceRepresentationModel, changedTradeoffModel,
      changedScopeModel, changedDispersionIdentificationModel,
      sensitivityModel, sensitivityContext, selectedModel, modelAt]

end ModelSensitivity

open PhysicsLogic.Philosophy.EpistemicStatus

noncomputable section

inductive PhysicalOperationalMeasurementSource where
  | heisenberg1927
  | ozawa2003
deriving DecidableEq, Repr

inductive PhysicalOperationalMeasurementDerivation where
  | correctedGammaMicroscopeWaveAndRecoil
  | separatePreparedGaussianFourierWidth
  | systemProbeRmsNoiseAndDisturbance
  | noiseDisturbanceCommutatorIdentity
  | universalCorrelationAndGeneralizedBounds
  | independentInterventionProductBound
deriving DecidableEq, Repr

inductive PhysicalOperationalMeasurementBranch where
  | apertureLimitedPositionResolution
  | beamDivergenceMomentumRecoil
  | operationalAccuracyOrderWindow
  | preparedStateDispersionNotOperationalNoise
  | zeroNoiseDependentIntervention
  | zeroDisturbanceDependentIntervention
  | universalCorrelationTerm
  | generalizedDispersionCrossTerms
  | conditionalIndependentProduct
  | selectedInputNoiseNotUniversalPrecision
deriving DecidableEq, Repr

inductive PhysicalOperationalMeasurementScopeClaim where
  | microscopeResolutionRequiresWavelengthAndBeamAperture
  | recoilDirectionRequiresTheProofStageWaveCorrection
  | preparedStateSpreadDiffersFromMeasurementError
  | dependentInterventionCanViolateTheProductOnlyBound
  | correlationAndDispersionTermsRestoreTheUniversalBounds
  | independentInterventionRestoresTheProductOnlyBound
  | zeroNoiseOnOneStateDoesNotProveUniversalApparatusPrecision
  | everyMeasurementSatisfiesTheProductOnlyBound
  | statePreparationDispersionIsAlwaysOperationalNoise
  | discontinuousComptonRecoilAloneSuppliesBeamDirection
  | correctedMicroscopeDerivesAnExactUniversalCoefficient
  | singleStateZeroNoiseProvesAnApparatusPreciseOnEveryState
deriving DecidableEq, Repr

structure PhysicalOperationalMeasurementReadout where
  source : PhysicalOperationalMeasurementSource
  derivation : PhysicalOperationalMeasurementDerivation
  branch : PhysicalOperationalMeasurementBranch
  model :
    OperationalErrorDisturbanceModel
      OperationalDescription OperationalSystem OperationalState
      OperationalPreparation OperationalIntervention OperationalProcedure
      OperationalApparatus OperationalObservable OperationalRecord
      OperationalErrorValue OperationalDisturbanceValue OperationalBound
      OperationalRegime
  illuminationWavelengthValue : Real
  apertureSineValue : Real
  planckConstantValue : Real
  reducedPlanckConstantValue : Real
  photonMomentumValue : Real
  opticalResolutionValue : Real
  recoilDirectionUncertaintyValue : Real
  microscopeAccuracyValue : Real
  microscopeDisturbanceValue : Real
  preparedPositionDispersionValue : Real
  preparedMomentumDispersionValue : Real
  noiseSecondMomentValue : Real
  disturbanceSecondMomentValue : Real
  rmsMeasurementNoiseValue : Real
  rmsObservableDisturbanceValue : Real
  measuredObservableDispersionValue : Real
  disturbedObservableDispersionValue : Real
  inputCommutatorMagnitudeValue : Real
  noiseDisturbanceCommutatorValue : Real
  noiseInputObservableCommutatorValue : Real
  inputDisturbanceCommutatorValue : Real
  correlationMagnitudeValue : Real
  commutatorHalfBoundValue : Real
  incidentWaveTheoryRetained : Bool
  beamDivergenceCorrectionRetained : Bool
  independentInterventionRetained : Bool
  zeroNoiseForSelectedInput : Bool
  zeroNoiseForEveryInput : Bool
  apparatusUniversallyPrecise : Bool
  exactMicroscopeCoefficientUniversallyEstablished : Bool

def PhysicalHeisenbergApertureLimitedResolutionAt
    (readout : PhysicalOperationalMeasurementReadout) : Prop :=
  readout.source = .heisenberg1927 ∧
    readout.derivation = .correctedGammaMicroscopeWaveAndRecoil ∧
      readout.branch = .apertureLimitedPositionResolution ∧
        readout.model = physicalOperationalDisturbanceModel ∧
          0 < readout.illuminationWavelengthValue ∧
            0 < readout.apertureSineValue ∧
              readout.apertureSineValue ≤ 1 ∧
                readout.opticalResolutionValue =
                    readout.illuminationWavelengthValue /
                      (2 * readout.apertureSineValue) ∧
                  readout.incidentWaveTheoryRetained = true

def PhysicalHeisenbergCorrectedBeamRecoilAt
    (readout : PhysicalOperationalMeasurementReadout) : Prop :=
  readout.source = .heisenberg1927 ∧
    readout.derivation = .correctedGammaMicroscopeWaveAndRecoil ∧
      readout.branch = .beamDivergenceMomentumRecoil ∧
        readout.model = physicalOperationalDisturbanceModel ∧
          0 < readout.planckConstantValue ∧
            readout.photonMomentumValue =
                readout.planckConstantValue /
                  readout.illuminationWavelengthValue ∧
              readout.recoilDirectionUncertaintyValue =
                  readout.photonMomentumValue * readout.apertureSineValue ∧
                0 < readout.recoilDirectionUncertaintyValue ∧
                  readout.incidentWaveTheoryRetained = true ∧
                    readout.beamDivergenceCorrectionRetained = true

def PhysicalHeisenbergOperationalAccuracyOrderAt
    (readout : PhysicalOperationalMeasurementReadout) : Prop :=
  readout.source = .heisenberg1927 ∧
    readout.derivation = .correctedGammaMicroscopeWaveAndRecoil ∧
      readout.branch = .operationalAccuracyOrderWindow ∧
        readout.model = physicalOperationalDisturbanceModel ∧
          readout.microscopeAccuracyValue = readout.opticalResolutionValue ∧
            readout.microscopeDisturbanceValue =
                readout.recoilDirectionUncertaintyValue ∧
              readout.microscopeAccuracyValue *
                  readout.microscopeDisturbanceValue =
                    readout.planckConstantValue / 2 ∧
                readout.exactMicroscopeCoefficientUniversallyEstablished = false

def PhysicalHeisenbergPreparedDispersionIsSeparateAt
    (readout : PhysicalOperationalMeasurementReadout) : Prop :=
  readout.source = .heisenberg1927 ∧
    readout.derivation = .separatePreparedGaussianFourierWidth ∧
      readout.branch = .preparedStateDispersionNotOperationalNoise ∧
        readout.model = physicalOperationalDisturbanceModel ∧
          readout.reducedPlanckConstantValue =
              readout.planckConstantValue / (2 * Real.pi) ∧
            readout.preparedPositionDispersionValue *
                readout.preparedMomentumDispersionValue =
                  readout.reducedPlanckConstantValue / 2 ∧
              readout.preparedPositionDispersionValue ≠
                  readout.microscopeAccuracyValue ∧
                readout.preparedMomentumDispersionValue ≠
                  readout.microscopeDisturbanceValue

def PhysicalOzawaRmsNoiseAndDisturbanceAt
    (readout : PhysicalOperationalMeasurementReadout) : Prop :=
  readout.source = .ozawa2003 ∧
    readout.derivation = .systemProbeRmsNoiseAndDisturbance ∧
      readout.branch = .zeroNoiseDependentIntervention ∧
        readout.model = operationalDisturbanceControlModel ∧
          0 ≤ readout.rmsMeasurementNoiseValue ∧
            0 ≤ readout.rmsObservableDisturbanceValue ∧
              readout.rmsMeasurementNoiseValue ^ 2 =
                  readout.noiseSecondMomentValue ∧
                readout.rmsObservableDisturbanceValue ^ 2 =
                    readout.disturbanceSecondMomentValue ∧
                  readout.rmsMeasurementNoiseValue = 0 ∧
                    0 < readout.rmsObservableDisturbanceValue ∧
                      readout.independentInterventionRetained = false

def PhysicalOzawaNoiseDisturbanceCommutatorIdentityAt
    (readout : PhysicalOperationalMeasurementReadout) : Prop :=
  readout.source = .ozawa2003 ∧
    readout.derivation = .noiseDisturbanceCommutatorIdentity ∧
      readout.branch = .universalCorrelationTerm ∧
        readout.model = operationalDisturbanceControlModel ∧
          readout.noiseDisturbanceCommutatorValue +
              readout.noiseInputObservableCommutatorValue +
                readout.inputDisturbanceCommutatorValue =
                  -readout.inputCommutatorMagnitudeValue ∧
            readout.correlationMagnitudeValue =
                |readout.noiseInputObservableCommutatorValue +
                  readout.inputDisturbanceCommutatorValue| ∧
              readout.commutatorHalfBoundValue =
                readout.inputCommutatorMagnitudeValue / 2

def PhysicalOzawaUniversalCorrelationBoundAt
    (readout : PhysicalOperationalMeasurementReadout) : Prop :=
  readout.source = .ozawa2003 ∧
    readout.derivation = .universalCorrelationAndGeneralizedBounds ∧
      readout.branch = .universalCorrelationTerm ∧
        readout.model = operationalDisturbanceControlModel ∧
          0 < readout.commutatorHalfBoundValue ∧
            readout.commutatorHalfBoundValue ≤
                readout.rmsMeasurementNoiseValue *
                    readout.rmsObservableDisturbanceValue +
                  readout.correlationMagnitudeValue / 2 ∧
              readout.rmsMeasurementNoiseValue *
                  readout.rmsObservableDisturbanceValue <
                    readout.commutatorHalfBoundValue ∧
                readout.independentInterventionRetained = false

def PhysicalOzawaGeneralizedDispersionCrossTermsAt
    (readout : PhysicalOperationalMeasurementReadout) : Prop :=
  readout.source = .ozawa2003 ∧
    readout.derivation = .universalCorrelationAndGeneralizedBounds ∧
      readout.branch = .generalizedDispersionCrossTerms ∧
        readout.model = operationalDisturbanceControlModel ∧
          0 < readout.commutatorHalfBoundValue ∧
            readout.commutatorHalfBoundValue ≤
              readout.rmsMeasurementNoiseValue *
                  readout.rmsObservableDisturbanceValue +
                readout.rmsMeasurementNoiseValue *
                  readout.disturbedObservableDispersionValue +
                readout.measuredObservableDispersionValue *
                  readout.rmsObservableDisturbanceValue

def PhysicalOzawaIndependentInterventionProductAt
    (readout : PhysicalOperationalMeasurementReadout) : Prop :=
  readout.source = .ozawa2003 ∧
    readout.derivation = .independentInterventionProductBound ∧
      readout.branch = .conditionalIndependentProduct ∧
        readout.model = operationalDisturbanceControlModel ∧
          readout.independentInterventionRetained = true ∧
            readout.noiseInputObservableCommutatorValue = 0 ∧
              readout.inputDisturbanceCommutatorValue = 0 ∧
                readout.correlationMagnitudeValue = 0 ∧
                  readout.commutatorHalfBoundValue ≤
                    readout.rmsMeasurementNoiseValue *
                      readout.rmsObservableDisturbanceValue

def PhysicalOzawaSelectedInputNoiseScopeAt
    (readout : PhysicalOperationalMeasurementReadout) : Prop :=
  readout.source = .ozawa2003 ∧
    readout.derivation = .systemProbeRmsNoiseAndDisturbance ∧
      readout.branch = .selectedInputNoiseNotUniversalPrecision ∧
        readout.model = operationalDisturbanceControlModel ∧
          readout.zeroNoiseForSelectedInput = true ∧
            readout.zeroNoiseForEveryInput = false ∧
              readout.apparatusUniversallyPrecise = false

def physicalHeisenbergApertureResolutionReadout :
    PhysicalOperationalMeasurementReadout where
  source := .heisenberg1927
  derivation := .correctedGammaMicroscopeWaveAndRecoil
  branch := .apertureLimitedPositionResolution
  model := physicalOperationalDisturbanceModel
  illuminationWavelengthValue := 2
  apertureSineValue := 1 / 2
  planckConstantValue := 4 * Real.pi
  reducedPlanckConstantValue := 2
  photonMomentumValue := 2 * Real.pi
  opticalResolutionValue := 2
  recoilDirectionUncertaintyValue := Real.pi
  microscopeAccuracyValue := 2
  microscopeDisturbanceValue := Real.pi
  preparedPositionDispersionValue := 4
  preparedMomentumDispersionValue := 1 / 4
  noiseSecondMomentValue := 0
  disturbanceSecondMomentValue := 1
  rmsMeasurementNoiseValue := 0
  rmsObservableDisturbanceValue := 1
  measuredObservableDispersionValue := 1
  disturbedObservableDispersionValue := 1
  inputCommutatorMagnitudeValue := 2
  noiseDisturbanceCommutatorValue := 0
  noiseInputObservableCommutatorValue := 0
  inputDisturbanceCommutatorValue := -2
  correlationMagnitudeValue := 2
  commutatorHalfBoundValue := 1
  incidentWaveTheoryRetained := true
  beamDivergenceCorrectionRetained := true
  independentInterventionRetained := false
  zeroNoiseForSelectedInput := true
  zeroNoiseForEveryInput := false
  apparatusUniversallyPrecise := false
  exactMicroscopeCoefficientUniversallyEstablished := false

def physicalHeisenbergCorrectedRecoilReadout :=
  { physicalHeisenbergApertureResolutionReadout with
    branch := .beamDivergenceMomentumRecoil }

def physicalHeisenbergAccuracyOrderReadout :=
  { physicalHeisenbergApertureResolutionReadout with
    branch := .operationalAccuracyOrderWindow }

def physicalHeisenbergPreparedGaussianReadout :=
  { physicalHeisenbergApertureResolutionReadout with
    derivation := .separatePreparedGaussianFourierWidth
    branch := .preparedStateDispersionNotOperationalNoise }

def physicalOzawaZeroNoiseReadout :=
  { physicalHeisenbergApertureResolutionReadout with
    source := .ozawa2003
    derivation := .systemProbeRmsNoiseAndDisturbance
    branch := .zeroNoiseDependentIntervention
    model := operationalDisturbanceControlModel }

def physicalOzawaCommutatorIdentityReadout :=
  { physicalOzawaZeroNoiseReadout with
    derivation := .noiseDisturbanceCommutatorIdentity
    branch := .universalCorrelationTerm }

def physicalOzawaUniversalCorrelationReadout :=
  { physicalOzawaZeroNoiseReadout with
    derivation := .universalCorrelationAndGeneralizedBounds
    branch := .universalCorrelationTerm }

def physicalOzawaGeneralizedCrossTermReadout :=
  { physicalOzawaUniversalCorrelationReadout with
    branch := .generalizedDispersionCrossTerms }

def physicalOzawaZeroDisturbanceCrossTermReadout :=
  { physicalOzawaGeneralizedCrossTermReadout with
    branch := .generalizedDispersionCrossTerms
    noiseSecondMomentValue := 1
    disturbanceSecondMomentValue := 0
    rmsMeasurementNoiseValue := 1
    rmsObservableDisturbanceValue := 0
    noiseInputObservableCommutatorValue := -2
    inputDisturbanceCommutatorValue := 0 }

def physicalOzawaIndependentProductReadout :=
  { physicalOzawaZeroNoiseReadout with
    derivation := .independentInterventionProductBound
    branch := .conditionalIndependentProduct
    noiseSecondMomentValue := 1
    rmsMeasurementNoiseValue := 1
    noiseDisturbanceCommutatorValue := -2
    inputDisturbanceCommutatorValue := 0
    correlationMagnitudeValue := 0
    independentInterventionRetained := true
    zeroNoiseForSelectedInput := false }

def physicalOzawaSelectedInputNoiseReadout :=
  { physicalOzawaZeroNoiseReadout with
    branch := .selectedInputNoiseNotUniversalPrecision }

def physicalHeisenbergZeroApertureControl :=
  { physicalHeisenbergApertureResolutionReadout with apertureSineValue := 0 }

def physicalHeisenbergMissingBeamCorrectionControl :=
  { physicalHeisenbergCorrectedRecoilReadout with
    beamDivergenceCorrectionRetained := false }

def physicalHeisenbergDispersionAsNoiseControl :=
  { physicalHeisenbergPreparedGaussianReadout with
    preparedPositionDispersionValue := 2 }

def physicalHeisenbergExactUniversalCoefficientControl :=
  { physicalHeisenbergAccuracyOrderReadout with
    exactMicroscopeCoefficientUniversallyEstablished := true }

def physicalOzawaWrongSecondMomentControl :=
  { physicalOzawaZeroNoiseReadout with noiseSecondMomentValue := 1 }

def physicalOzawaMissingCommutatorTermControl :=
  { physicalOzawaCommutatorIdentityReadout with
    inputDisturbanceCommutatorValue := 0 }

def physicalOzawaErasedCorrelationControl :=
  { physicalOzawaUniversalCorrelationReadout with
    correlationMagnitudeValue := 0 }

def physicalOzawaErasedCrossTermsControl :=
  { physicalOzawaGeneralizedCrossTermReadout with
    measuredObservableDispersionValue := 0 }

def physicalOzawaDependentInterventionDeclaredIndependentControl :=
  { physicalOzawaIndependentProductReadout with
    independentInterventionRetained := false }

def physicalOzawaSingleStatePrecisionOverclaimControl :=
  { physicalOzawaSelectedInputNoiseReadout with
    apparatusUniversallyPrecise := true }

def physicalOperationalMeasurementPossibility :
    PossibilityStatusContext
      PhysicalOperationalMeasurementScopeClaim
      PhysicalOperationalMeasurementSource where
  consideredPossibleAt
    | .correctedMicroscopeDerivesAnExactUniversalCoefficient,
        .heisenberg1927 => True
    | _, _ => False

def physicalOperationalMeasurementEstablishment :
    EstablishmentStatusContext
      PhysicalOperationalMeasurementScopeClaim
      PhysicalOperationalMeasurementSource where
  establishedAt
    | .microscopeResolutionRequiresWavelengthAndBeamAperture,
        .heisenberg1927 => True
    | .recoilDirectionRequiresTheProofStageWaveCorrection,
        .heisenberg1927 => True
    | .preparedStateSpreadDiffersFromMeasurementError,
        .heisenberg1927 => True
    | .dependentInterventionCanViolateTheProductOnlyBound, .ozawa2003 => True
    | .correlationAndDispersionTermsRestoreTheUniversalBounds,
        .ozawa2003 => True
    | .independentInterventionRestoresTheProductOnlyBound,
        .ozawa2003 => True
    | .zeroNoiseOnOneStateDoesNotProveUniversalApparatusPrecision,
        .ozawa2003 => True
    | _, _ => False

theorem physical_heisenberg_microscope_resolution_retains_wavelength_and_aperture :
    PhysicalHeisenbergApertureLimitedResolutionAt
        physicalHeisenbergApertureResolutionReadout ∧
      physicalHeisenbergApertureResolutionReadout.opticalResolutionValue = 2 := by
  norm_num [PhysicalHeisenbergApertureLimitedResolutionAt,
    physicalHeisenbergApertureResolutionReadout]
  change (2 : Real) = 2 / 1
  norm_num

theorem physical_heisenberg_corrected_recoil_requires_wave_and_beam_divergence :
    PhysicalHeisenbergCorrectedBeamRecoilAt
        physicalHeisenbergCorrectedRecoilReadout ∧
      0 < physicalHeisenbergCorrectedRecoilReadout.recoilDirectionUncertaintyValue := by
  have piPositive : 0 < Real.pi := Real.pi_pos
  norm_num [PhysicalHeisenbergCorrectedBeamRecoilAt,
    physicalHeisenbergCorrectedRecoilReadout,
    physicalHeisenbergApertureResolutionReadout, piPositive]
  constructor
  · change (2 * Real.pi : Real) = 4 * Real.pi / 2
    ring
  · change (Real.pi : Real) = 2 * Real.pi * (1 / 2)
    ring

theorem physical_heisenberg_operational_product_is_not_a_universal_exact_claim :
    PhysicalHeisenbergOperationalAccuracyOrderAt
        physicalHeisenbergAccuracyOrderReadout ∧
      ¬PhysicalHeisenbergOperationalAccuracyOrderAt
        physicalHeisenbergExactUniversalCoefficientControl := by
  simp [PhysicalHeisenbergOperationalAccuracyOrderAt,
    physicalHeisenbergAccuracyOrderReadout,
    physicalHeisenbergExactUniversalCoefficientControl,
    physicalHeisenbergApertureResolutionReadout]
  ring

theorem physical_heisenberg_prepared_gaussian_widths_differ_from_apparatus_error :
    PhysicalHeisenbergPreparedDispersionIsSeparateAt
        physicalHeisenbergPreparedGaussianReadout ∧
      physicalHeisenbergPreparedGaussianReadout.preparedPositionDispersionValue = 4 := by
  have piPositive : 0 < Real.pi := Real.pi_pos
  constructor
  · refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · change (2 : Real) = (4 * Real.pi) / (2 * Real.pi)
      field_simp
      ring
    · norm_num [physicalHeisenbergPreparedGaussianReadout,
        physicalHeisenbergApertureResolutionReadout]
      change (1 : Real) = 1
      norm_num
    · norm_num [physicalHeisenbergPreparedGaussianReadout,
        physicalHeisenbergApertureResolutionReadout]
    · change (1 / 4 : Real) ≠ Real.pi
      have bound : (1 : Real) < Real.pi := by
        linarith [Real.pi_gt_three]
      linarith
  · rfl

theorem physical_ozawa_rms_definitions_allow_zero_noise_with_positive_disturbance :
    PhysicalOzawaRmsNoiseAndDisturbanceAt physicalOzawaZeroNoiseReadout ∧
      physicalOzawaZeroNoiseReadout.rmsMeasurementNoiseValue = 0 ∧
        physicalOzawaZeroNoiseReadout.rmsObservableDisturbanceValue = 1 := by
  norm_num [PhysicalOzawaRmsNoiseAndDisturbanceAt,
    physicalOzawaZeroNoiseReadout,
    physicalHeisenbergApertureResolutionReadout]

theorem physical_ozawa_commutator_identity_retains_both_intervention_terms :
    PhysicalOzawaNoiseDisturbanceCommutatorIdentityAt
        physicalOzawaCommutatorIdentityReadout ∧
      ¬PhysicalOzawaNoiseDisturbanceCommutatorIdentityAt
        physicalOzawaMissingCommutatorTermControl := by
  norm_num [PhysicalOzawaNoiseDisturbanceCommutatorIdentityAt,
    physicalOzawaCommutatorIdentityReadout,
    physicalOzawaMissingCommutatorTermControl,
    physicalOzawaZeroNoiseReadout,
    physicalHeisenbergApertureResolutionReadout]

theorem physical_ozawa_universal_correlation_bound_can_violate_product_only_bound :
    PhysicalOzawaUniversalCorrelationBoundAt
        physicalOzawaUniversalCorrelationReadout ∧
      physicalOzawaUniversalCorrelationReadout.rmsMeasurementNoiseValue *
        physicalOzawaUniversalCorrelationReadout.rmsObservableDisturbanceValue = 0 := by
  norm_num [PhysicalOzawaUniversalCorrelationBoundAt,
    physicalOzawaUniversalCorrelationReadout,
    physicalOzawaZeroNoiseReadout,
    physicalHeisenbergApertureResolutionReadout]

theorem physical_ozawa_generalized_bound_covers_zero_noise_and_zero_disturbance :
    PhysicalOzawaGeneralizedDispersionCrossTermsAt
        physicalOzawaGeneralizedCrossTermReadout ∧
      PhysicalOzawaGeneralizedDispersionCrossTermsAt
        physicalOzawaZeroDisturbanceCrossTermReadout := by
  norm_num [PhysicalOzawaGeneralizedDispersionCrossTermsAt,
    physicalOzawaGeneralizedCrossTermReadout,
    physicalOzawaZeroDisturbanceCrossTermReadout,
    physicalOzawaUniversalCorrelationReadout,
    physicalOzawaZeroNoiseReadout,
    physicalHeisenbergApertureResolutionReadout]

theorem physical_ozawa_product_bound_requires_independent_intervention :
    PhysicalOzawaIndependentInterventionProductAt
        physicalOzawaIndependentProductReadout ∧
      ¬PhysicalOzawaIndependentInterventionProductAt
        physicalOzawaDependentInterventionDeclaredIndependentControl := by
  norm_num [PhysicalOzawaIndependentInterventionProductAt,
    physicalOzawaIndependentProductReadout,
    physicalOzawaDependentInterventionDeclaredIndependentControl,
    physicalOzawaZeroNoiseReadout,
    physicalHeisenbergApertureResolutionReadout]

theorem physical_ozawa_single_state_zero_noise_does_not_establish_universal_precision :
    PhysicalOzawaSelectedInputNoiseScopeAt physicalOzawaSelectedInputNoiseReadout ∧
      ¬PhysicalOzawaSelectedInputNoiseScopeAt
        physicalOzawaSingleStatePrecisionOverclaimControl := by
  simp [PhysicalOzawaSelectedInputNoiseScopeAt,
    physicalOzawaSelectedInputNoiseReadout,
    physicalOzawaSingleStatePrecisionOverclaimControl,
    physicalOzawaZeroNoiseReadout,
    physicalHeisenbergApertureResolutionReadout]

theorem operational_measurement_source_mutations_are_independently_falsifiable :
    ¬PhysicalHeisenbergApertureLimitedResolutionAt
        physicalHeisenbergZeroApertureControl ∧
      ¬PhysicalHeisenbergCorrectedBeamRecoilAt
          physicalHeisenbergMissingBeamCorrectionControl ∧
        ¬PhysicalHeisenbergPreparedDispersionIsSeparateAt
            physicalHeisenbergDispersionAsNoiseControl ∧
          ¬PhysicalOzawaRmsNoiseAndDisturbanceAt
              physicalOzawaWrongSecondMomentControl ∧
            ¬PhysicalOzawaUniversalCorrelationBoundAt
                physicalOzawaErasedCorrelationControl ∧
              ¬PhysicalOzawaGeneralizedDispersionCrossTermsAt
                  physicalOzawaErasedCrossTermsControl ∧
                ¬PhysicalOzawaNoiseDisturbanceCommutatorIdentityAt
                    physicalOzawaMissingCommutatorTermControl ∧
                  ¬PhysicalOzawaIndependentInterventionProductAt
                      physicalOzawaDependentInterventionDeclaredIndependentControl ∧
                    ¬PhysicalOzawaSelectedInputNoiseScopeAt
                      physicalOzawaSingleStatePrecisionOverclaimControl := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    physical_ozawa_commutator_identity_retains_both_intervention_terms.2,
    physical_ozawa_product_bound_requires_independent_intervention.2,
    physical_ozawa_single_state_zero_noise_does_not_establish_universal_precision.2⟩
  all_goals norm_num [PhysicalHeisenbergApertureLimitedResolutionAt,
    PhysicalHeisenbergCorrectedBeamRecoilAt,
    PhysicalHeisenbergPreparedDispersionIsSeparateAt,
    PhysicalOzawaRmsNoiseAndDisturbanceAt,
    PhysicalOzawaUniversalCorrelationBoundAt,
    PhysicalOzawaGeneralizedDispersionCrossTermsAt,
    physicalHeisenbergZeroApertureControl,
    physicalHeisenbergMissingBeamCorrectionControl,
    physicalHeisenbergDispersionAsNoiseControl,
    physicalOzawaWrongSecondMomentControl,
    physicalOzawaErasedCorrelationControl,
    physicalOzawaErasedCrossTermsControl,
    physicalHeisenbergCorrectedRecoilReadout,
    physicalHeisenbergPreparedGaussianReadout,
    physicalOzawaGeneralizedCrossTermReadout,
    physicalOzawaUniversalCorrelationReadout,
    physicalOzawaZeroNoiseReadout,
    physicalHeisenbergApertureResolutionReadout]

theorem operational_measurement_source_overclaims_remain_epistemically_unestablished :
    physicalOperationalMeasurementPossibility.consideredPossibleAt
        .correctedMicroscopeDerivesAnExactUniversalCoefficient
          .heisenberg1927 ∧
      ¬physicalOperationalMeasurementEstablishment.establishedAt
          .correctedMicroscopeDerivesAnExactUniversalCoefficient
            .heisenberg1927 ∧
        ¬physicalOperationalMeasurementEstablishment.establishedAt
            .discontinuousComptonRecoilAloneSuppliesBeamDirection
              .heisenberg1927 ∧
          ¬physicalOperationalMeasurementEstablishment.establishedAt
              .everyMeasurementSatisfiesTheProductOnlyBound .ozawa2003 ∧
            ¬physicalOperationalMeasurementEstablishment.establishedAt
                .statePreparationDispersionIsAlwaysOperationalNoise
                  .ozawa2003 ∧
              ¬physicalOperationalMeasurementEstablishment.establishedAt
                .singleStateZeroNoiseProvesAnApparatusPreciseOnEveryState
                  .ozawa2003 := by
  simp [physicalOperationalMeasurementPossibility,
    physicalOperationalMeasurementEstablishment]

theorem
    operational_measurement_sources_distinguish_microscope_recoil_ozawa_correlation_and_precision_scope :
    PhysicalHeisenbergApertureLimitedResolutionAt
        physicalHeisenbergApertureResolutionReadout ∧
      PhysicalHeisenbergCorrectedBeamRecoilAt
          physicalHeisenbergCorrectedRecoilReadout ∧
        PhysicalHeisenbergOperationalAccuracyOrderAt
            physicalHeisenbergAccuracyOrderReadout ∧
          PhysicalHeisenbergPreparedDispersionIsSeparateAt
              physicalHeisenbergPreparedGaussianReadout ∧
            PhysicalOzawaRmsNoiseAndDisturbanceAt
                physicalOzawaZeroNoiseReadout ∧
              PhysicalOzawaNoiseDisturbanceCommutatorIdentityAt
                  physicalOzawaCommutatorIdentityReadout ∧
                PhysicalOzawaUniversalCorrelationBoundAt
                    physicalOzawaUniversalCorrelationReadout ∧
                  PhysicalOzawaGeneralizedDispersionCrossTermsAt
                      physicalOzawaGeneralizedCrossTermReadout ∧
                    PhysicalOzawaIndependentInterventionProductAt
                        physicalOzawaIndependentProductReadout ∧
                      PhysicalOzawaSelectedInputNoiseScopeAt
                        physicalOzawaSelectedInputNoiseReadout :=
  ⟨physical_heisenberg_microscope_resolution_retains_wavelength_and_aperture.1,
    physical_heisenberg_corrected_recoil_requires_wave_and_beam_divergence.1,
    physical_heisenberg_operational_product_is_not_a_universal_exact_claim.1,
    physical_heisenberg_prepared_gaussian_widths_differ_from_apparatus_error.1,
    physical_ozawa_rms_definitions_allow_zero_noise_with_positive_disturbance.1,
    physical_ozawa_commutator_identity_retains_both_intervention_terms.1,
    physical_ozawa_universal_correlation_bound_can_violate_product_only_bound.1,
    physical_ozawa_generalized_bound_covers_zero_noise_and_zero_disturbance.1,
    physical_ozawa_product_bound_requires_independent_intervention.1,
    physical_ozawa_single_state_zero_noise_does_not_establish_universal_precision.1⟩

end

end Countermodels

end OperationalErrorDisturbanceContext

end PhysicsLogic.Framework
