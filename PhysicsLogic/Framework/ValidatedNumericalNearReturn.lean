import PhysicsLogic.Framework.ValidatedNumericalPrediction
import PhysicsLogic.Paradigm.EntropyAndIrreversibility
import PhysicsLogic.Paradigm.ExplanationModes
import PhysicsLogic.Philosophy.EpistemicStatus
import PhysicsLogic.Philosophy.TheoryModel
import Mathlib.Tactic

/-!
# Validated Numerical Near Return

Fermi-Pasta-Ulam 1955 and Zabusky-Kruskal 1965 independently use the same
narrow inference. A finite numerical protocol is checked and interpreted as
reliable for one explicitly selected return-observable neighborhood. A
separate paper-local calculation then evolves the selected initial state to
the model's selected final state inside that same neighborhood at a positive
time. The output-led established result states the selected setup, checks,
observable-specific reliability, evolution, and neighborhood return directly;
the complete paper-supplied route is reconstructed from those facts.

The generic route does not presume a nonlinear chain, the Korteweg-de Vries
equation, a Fourier mode, a soliton, equipartition, mixing, or ergodicity.
Independently inhabited physical readouts below distinguish the original
fixed-endpoint FPU chain and first-mode-energy criterion from the periodic
KdV soliton train and waveform criterion, including their different numerical
validation assumptions. Neither readout turns neighborhood return into
exact full-state recurrence or finite numerical evidence into an asymptotic
thermalization theorem.
-/

set_option autoImplicit false

namespace PhysicsLogic.Framework

open PhysicsLogic.Philosophy.EpistemicStatus
open PhysicsLogic.Philosophy.TheoryModel
open PhysicsLogic.Paradigm.EntropyAndIrreversibility
open PhysicsLogic.Paradigm.ExplanationModes

universe uSystem uRun uState uTime uTheory uWorld uDerivation

/--
A selected near-return calculation is proof-free physical data. Besides the
six selected values, including the observable-neighborhood criterion, it
retains every proposition-valued relation used by
the shared route. It contains no validation, reliability, evolution,
neighborhood-return, theory-use, or representation proof.
-/
structure ValidatedNumericalNearReturnCalculationModel
    (System : Type uSystem)
    (Run : Type uRun)
    (State : Type uState)
    (Time : Type uTime) where
  system : System
  run : Run
  initialState : State
  returnTime : Time
  finalState : State
  returnObservableNeighborhood : State → State → Prop
  evolution : System → EvolutionReturnContext State Time
  runForSystem : System → Run → Prop
  regimeValidForRun : System → Run → Prop
  initialStateForRun : Run → State
  returnTimeForRun : Run → Time
  returnObservableNeighborhoodSelectedForRun :
    Run → (State → State → Prop) → Prop
  numericalProtocol : Run → Prop
  validationChecksPass : Run → Prop
  reliableForReturnObservable :
    Run → (State → State → Prop) → Prop

/-!
The proof-free selected data constrained by a validated near-return route. It
contains no protocol, validation, reliability, evolution, or near-return
proof.
-/
structure ValidatedNumericalNearReturnConstraint
    (System : Type uSystem)
    (Run : Type uRun)
    (State : Type uState)
    (Time : Type uTime) where
  system : System
  run : Run
  initialState : State
  returnTime : Time
  finalState : State
  returnObservableNeighborhood : State -> State -> Prop

/-!
The source-sensitive constraint pairs the selected numerical constraint with
one typed paper-local derivation and an independent proposition saying
whether that derivation obtains. It stores no completed shared route.
-/
structure ValidatedNumericalNearReturnDerivationConstraint
    (System : Type uSystem)
    (Run : Type uRun)
    (State : Type uState)
    (Time : Type uTime)
    (Derivation : Type uDerivation) where
  numericalConstraint :
    ValidatedNumericalNearReturnConstraint System Run State Time
  sourceDerivation : Derivation
  derivationObtains : Derivation -> Prop

/-!
The selected finite observable-neighborhood return explained by the route.
This type contains no validation or source-derivation data.
-/
structure ObservableNeighborhoodNearReturnPhenomenon
    (System : Type uSystem)
    (State : Type uState)
    (Time : Type uTime) where
  system : System
  initialState : State
  returnTime : Time
  finalState : State
  returnObservableNeighborhood : State -> State -> Prop

/-- The theory using a near-return calculation is distinct from the calculation. -/
structure ValidatedNumericalNearReturnTheory
    (Theory : Type uTheory)
    (System : Type uSystem)
    (Run : Type uRun)
    (State : Type uState)
    (Time : Type uTime) where
  theory : Theory
  calculation :
    ValidatedNumericalNearReturnCalculationModel System Run State Time

/-- The represented physical system is distinct from model and theory. -/
structure ValidatedNumericalNearReturnWorld
    (World : Type uWorld)
    (System : Type uSystem)
    (Run : Type uRun)
    (State : Type uState)
    (Time : Type uTime) where
  world : World
  calculation :
    ValidatedNumericalNearReturnCalculationModel System Run State Time

/--
Only claims established by the shared finite near-return route are eligible
for transfer. Exact recurrence, ergodicity, and thermalization are absent.
-/
inductive ValidatedNumericalNearReturnClaim where
  | selectedValidatedNearReturnSemantics
  | selectedReturnObservableNeighborhood
  | selectedNearReturnSetup
  | numericalProtocol
  | validationChecksPass
  | reliableForReturnObservable
  | returnEvolution
  | finalStateNearInitial
  | observableNearRecurrence
  | nonvacuousValidatedNumericalNearReturn
  | establishedValidatedNumericalNearReturn

/--
Paper-local meanings for a finite near-return calculation, the theory using
it, and the physical system it represents.
-/
structure ValidatedNumericalNearReturnInterpretation
    (Theory : Type uTheory)
    (World : Type uWorld)
    (System : Type uSystem)
    (Run : Type uRun)
    (State : Type uState)
    (Time : Type uTime) where
  theoryUsesValidatedNearReturnModel :
    Theory →
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time →
      Prop
  validatedNearReturnModelRepresentsWorld :
    ValidatedNumericalNearReturnCalculationModel
        System Run State Time →
      World → Prop
  theoryClaim :
    Theory →
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time →
      ValidatedNumericalNearReturnClaim → Prop
  physicalClaim :
    World →
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time →
      ValidatedNumericalNearReturnClaim → Prop

def validatedNumericalNearReturnTheoryAt
    {Theory : Type uTheory}
    {System : Type uSystem}
    {Run : Type uRun}
    {State : Type uState}
    {Time : Type uTime}
    (theory : Theory)
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) :
    ValidatedNumericalNearReturnTheory
      Theory System Run State Time :=
  ⟨theory, calculation⟩

def validatedNumericalNearReturnWorldAt
    {World : Type uWorld}
    {System : Type uSystem}
    {Run : Type uRun}
    {State : Type uState}
    {Time : Type uTime}
    (world : World)
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) :
    ValidatedNumericalNearReturnWorld
      World System Run State Time :=
  ⟨world, calculation⟩

structure ValidatedNumericalNearReturnContext
    (System : Type uSystem)
    (Run : Type uRun)
    (State : Type uState)
    (Time : Type uTime) where
  selectedSystem : System
  selectedRun : Run
  selectedFinalState : State
  selectedReturnObservableNeighborhood : State → State → Prop
  evolution : System → EvolutionReturnContext State Time
  runForSystem : System → Run → Prop
  regimeValidForRun : System → Run → Prop
  initialState : Run → State
  returnTime : Run → Time
  returnObservableNeighborhoodSelectedForRun :
    Run → (State → State → Prop) → Prop
  numericalProtocol : Run → Prop
  validationChecksPass : Run → Prop
  reliableForReturnObservable :
    Run → (State → State → Prop) → Prop

namespace ValidatedNumericalNearReturnCalculationModel

variable
  {System : Type uSystem}
  {Run : Type uRun}
  {State : Type uState}
  {Time : Type uTime}

/-- The selected proof-free numerical constraint. -/
def selectedValidatedNumericalNearReturnConstraint
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) :
    ValidatedNumericalNearReturnConstraint System Run State Time where
  system := calculation.system
  run := calculation.run
  initialState := calculation.initialState
  returnTime := calculation.returnTime
  finalState := calculation.finalState
  returnObservableNeighborhood :=
    calculation.returnObservableNeighborhood

/-- The selected numerical constraint with one paper-local derivation. -/
def selectedValidatedNumericalNearReturnDerivationConstraint
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    ValidatedNumericalNearReturnDerivationConstraint
      System Run State Time Derivation where
  numericalConstraint :=
    calculation.selectedValidatedNumericalNearReturnConstraint
  sourceDerivation := sourceDerivation
  derivationObtains := derivationObtains

/-- The output-side selected near-return phenomenon. -/
def selectedObservableNeighborhoodNearReturnPhenomenon
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) :
    ObservableNeighborhoodNearReturnPhenomenon System State Time where
  system := calculation.system
  initialState := calculation.initialState
  returnTime := calculation.returnTime
  finalState := calculation.finalState
  returnObservableNeighborhood :=
    calculation.returnObservableNeighborhood

/-!
Direct occurrence of the selected positive-time evolution and
observable-neighborhood return, separate from its numerical validation route.
-/
def SelectedObservableNeighborhoodNearReturnPhenomenonAt
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) : Prop :=
  (calculation.evolution calculation.system).positiveTime
      calculation.returnTime ∧
    (calculation.evolution calculation.system).evolves
        calculation.returnTime calculation.initialState
          calculation.finalState ∧
      calculation.returnObservableNeighborhood
        calculation.initialState calculation.finalState

def NumericalNearReturnSetup
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) : Prop :=
  calculation.initialState =
      calculation.initialStateForRun calculation.run ∧
    calculation.returnTime =
        calculation.returnTimeForRun calculation.run ∧
      calculation.runForSystem calculation.system calculation.run ∧
        calculation.regimeValidForRun
            calculation.system calculation.run ∧
          calculation.returnObservableNeighborhoodSelectedForRun
              calculation.run calculation.returnObservableNeighborhood ∧
            (calculation.evolution calculation.system).positiveTime
              calculation.returnTime

def ValidationCalculation
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) : Prop :=
  calculation.numericalProtocol calculation.run →
    calculation.validationChecksPass calculation.run

def ValidationInterpretationBridge
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) : Prop :=
  calculation.numericalProtocol calculation.run →
    calculation.validationChecksPass calculation.run →
      calculation.reliableForReturnObservable
        calculation.run calculation.returnObservableNeighborhood

def NearReturnCalculation
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) : Prop :=
  calculation.reliableForReturnObservable
      calculation.run calculation.returnObservableNeighborhood →
    (calculation.evolution calculation.system).evolves
        calculation.returnTime calculation.initialState
          calculation.finalState ∧
      calculation.returnObservableNeighborhood
        calculation.initialState calculation.finalState

def NearReturnTechnicalRouteApplicable
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) : Prop :=
  calculation.NumericalNearReturnSetup ∧
    calculation.numericalProtocol calculation.run ∧
      calculation.ValidationCalculation ∧
        calculation.ValidationInterpretationBridge ∧
          calculation.NearReturnCalculation

def ValidatedNumericalNearReturn
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) : Prop :=
  calculation.NumericalNearReturnSetup ∧
    calculation.numericalProtocol calculation.run ∧
      calculation.validationChecksPass calculation.run ∧
      calculation.reliableForReturnObservable
          calculation.run calculation.returnObservableNeighborhood ∧
        (calculation.evolution calculation.system).NearRecursAt
          calculation.returnObservableNeighborhood
          calculation.returnTime calculation.initialState

def SelectedNearReturnResult
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) : Prop :=
  (calculation.evolution calculation.system).evolves
      calculation.returnTime calculation.initialState
        calculation.finalState ∧
    calculation.returnObservableNeighborhood
      calculation.initialState calculation.finalState

/--
The model-native stopping point of the shared inference. The selected run
setup, numerical protocol, passed checks, observable-specific reliability,
and the model's selected final-state near return all hold directly at one
calculation. In particular, the final state is not merely retained as data
beside an existential recurrence witness.
-/
def NonvacuousValidatedNumericalNearReturnAt
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) : Prop :=
  calculation.NumericalNearReturnSetup ∧
    calculation.numericalProtocol calculation.run ∧
      calculation.validationChecksPass calculation.run ∧
        calculation.reliableForReturnObservable
            calculation.run calculation.returnObservableNeighborhood ∧
          (calculation.evolution calculation.system).evolves
              calculation.returnTime calculation.initialState
                calculation.finalState ∧
            calculation.returnObservableNeighborhood
              calculation.initialState calculation.finalState

end ValidatedNumericalNearReturnCalculationModel

namespace ValidatedNumericalNearReturnContext

variable
  {System : Type uSystem}
  {Run : Type uRun}
  {State : Type uState}
  {Time : Type uTime}
  (context :
    ValidatedNumericalNearReturnContext System Run State Time)

def calculationModelAt
    (system : System)
    (run : Run)
    (finalState : State)
    (returnObservableNeighborhood : State → State → Prop) :
    ValidatedNumericalNearReturnCalculationModel
      System Run State Time where
  system := system
  run := run
  initialState := context.initialState run
  returnTime := context.returnTime run
  finalState := finalState
  returnObservableNeighborhood := returnObservableNeighborhood
  evolution := context.evolution
  runForSystem := context.runForSystem
  regimeValidForRun := context.regimeValidForRun
  initialStateForRun := context.initialState
  returnTimeForRun := context.returnTime
  returnObservableNeighborhoodSelectedForRun :=
    context.returnObservableNeighborhoodSelectedForRun
  numericalProtocol := context.numericalProtocol
  validationChecksPass := context.validationChecksPass
  reliableForReturnObservable :=
    context.reliableForReturnObservable

/--
The unique near-return calculation selected by the context. Its initial state
and return time are derived from the context-owned run.
-/
def selectedModel :
    ValidatedNumericalNearReturnCalculationModel
      System Run State Time :=
  context.calculationModelAt
    context.selectedSystem context.selectedRun context.selectedFinalState
      context.selectedReturnObservableNeighborhood

/-!
The selected calculation is exactly the context-owned system, run, final
state, and observable-neighborhood criterion together with the derived
initial/time values and all nine
proposition-valued relation families. A candidate calculation cannot select
itself by supplying its own indices.
-/
def SelectedValidatedNumericalNearReturnSemanticsAt
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) : Prop :=
  calculation = context.selectedModel

theorem selected_semantics_expose_all_retained_data
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (selected :
      context.SelectedValidatedNumericalNearReturnSemanticsAt calculation) :
    calculation.initialState = context.initialState calculation.run ∧
      calculation.returnTime = context.returnTime calculation.run ∧
        calculation.returnObservableNeighborhood =
            context.selectedReturnObservableNeighborhood ∧
          calculation.evolution = context.evolution ∧
            calculation.runForSystem = context.runForSystem ∧
              calculation.regimeValidForRun = context.regimeValidForRun ∧
                calculation.initialStateForRun = context.initialState ∧
                  calculation.returnTimeForRun = context.returnTime ∧
                    calculation.returnObservableNeighborhoodSelectedForRun =
                        context.returnObservableNeighborhoodSelectedForRun ∧
                      calculation.numericalProtocol =
                          context.numericalProtocol ∧
                        calculation.validationChecksPass =
                            context.validationChecksPass ∧
                          calculation.reliableForReturnObservable =
                            context.reliableForReturnObservable := by
  have runEq : calculation.run = context.selectedRun := by
    simpa [SelectedValidatedNumericalNearReturnSemanticsAt,
      selectedModel, calculationModelAt] using
      congrArg (fun model => model.run) selected
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [SelectedValidatedNumericalNearReturnSemanticsAt,
      selectedModel, calculationModelAt, runEq] using
      congrArg
        (fun model => model.initialState)
        selected
  · simpa [SelectedValidatedNumericalNearReturnSemanticsAt,
      selectedModel, calculationModelAt, runEq] using
      congrArg
        (fun model => model.returnTime)
        selected
  · simpa [SelectedValidatedNumericalNearReturnSemanticsAt,
      selectedModel, calculationModelAt] using
      congrArg
        (fun model => model.returnObservableNeighborhood)
        selected
  · simpa [SelectedValidatedNumericalNearReturnSemanticsAt,
      selectedModel, calculationModelAt] using
      congrArg
        (fun model => model.evolution)
        selected
  · simpa [SelectedValidatedNumericalNearReturnSemanticsAt,
      selectedModel, calculationModelAt] using
      congrArg
        (fun model => model.runForSystem)
        selected
  · simpa [SelectedValidatedNumericalNearReturnSemanticsAt,
      selectedModel, calculationModelAt] using
      congrArg
        (fun model => model.regimeValidForRun)
        selected
  · simpa [SelectedValidatedNumericalNearReturnSemanticsAt,
      selectedModel, calculationModelAt] using
      congrArg
        (fun model => model.initialStateForRun)
        selected
  · simpa [SelectedValidatedNumericalNearReturnSemanticsAt,
      selectedModel, calculationModelAt] using
      congrArg
        (fun model => model.returnTimeForRun)
        selected
  · simpa [SelectedValidatedNumericalNearReturnSemanticsAt,
      selectedModel, calculationModelAt] using
      congrArg
        (fun model => model.returnObservableNeighborhoodSelectedForRun)
        selected
  · simpa [SelectedValidatedNumericalNearReturnSemanticsAt,
      selectedModel, calculationModelAt] using
      congrArg
        (fun model => model.numericalProtocol)
        selected
  · simpa [SelectedValidatedNumericalNearReturnSemanticsAt,
      selectedModel, calculationModelAt] using
      congrArg
        (fun model => model.validationChecksPass)
        selected
  · simpa [SelectedValidatedNumericalNearReturnSemanticsAt,
      selectedModel, calculationModelAt] using
      congrArg
        (fun model => model.reliableForReturnObservable)
        selected

/--
Forget the return-specific time structure while retaining the exact return
criterion as the lower prediction observable and the evolved state as its
reported value. The initial state remains an input to evolution and criterion
evaluation.
-/
def toValidatedNumericalPredictionContext :
    ValidatedNumericalPredictionContext
      System Run Run (State → State → Prop) State where
  selectedSystem := context.selectedSystem
  selectedRun := context.selectedRun
  selectedRegime := context.selectedRun
  selectedObservable := context.selectedReturnObservableNeighborhood
  selectedReportedValue := context.selectedFinalState
  predictions :=
    { observableIn := fun observable regime =>
        context.returnObservableNeighborhoodSelectedForRun regime observable
      predicts := fun description observable final =>
        (context.evolution description.1).evolves
            (context.returnTime description.2)
              (context.initialState description.2) final ∧
          observable (context.initialState description.2) final }
  validity :=
    { validAt := fun description regime =>
        description.2 = regime ∧
          context.runForSystem description.1 description.2 ∧
          context.regimeValidForRun description.1 description.2 }
  observableSelectedAt := fun observable _ run regime =>
    run = regime ∧
      observable = context.selectedReturnObservableNeighborhood
  numericalProtocolAt := fun _ run regime =>
    run = regime ∧ context.numericalProtocol run
  validationChecksPassAt := fun _ run regime =>
    run = regime ∧ context.validationChecksPass run
  reliableForObservableAt := fun _ run observable regime =>
    run = regime ∧
      observable = context.selectedReturnObservableNeighborhood ∧
        context.reliableForReturnObservable run observable
  numericalCalculationAt := fun system run observable final regime =>
    run = regime ∧
      (context.evolution system).evolves
          (context.returnTime run) (context.initialState run) final ∧
        observable (context.initialState run) final
  numericalResultRepresentsPredictionAt :=
    fun system run observable final regime =>
      run = regime ∧
        (context.evolution system).evolves
            (context.returnTime run) (context.initialState run) final ∧
          observable (context.initialState run) final

theorem validated_prediction_validity_retains_run_regime_identity
    (system : System) (run regime : Run)
    (valid :
      context.toValidatedNumericalPredictionContext.validity.validAt
        (system, run) regime) :
    run = regime :=
  valid.1

theorem validated_prediction_observable_retains_return_selection
    (observable : State → State → Prop) (regime : Run)
    (selected :
      context.toValidatedNumericalPredictionContext.predictions.observableIn
        observable regime) :
    context.returnObservableNeighborhoodSelectedForRun regime observable :=
  selected

def NumericalNearReturnSetupAt
    (_context :
      ValidatedNumericalNearReturnContext System Run State Time)
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) : Prop :=
  calculation.NumericalNearReturnSetup

def ValidationCalculationAt
    (_context :
      ValidatedNumericalNearReturnContext System Run State Time)
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) : Prop :=
  calculation.ValidationCalculation

def ValidationInterpretationBridgeAt
    (_context :
      ValidatedNumericalNearReturnContext System Run State Time)
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) : Prop :=
  calculation.ValidationInterpretationBridge

def NearReturnCalculationAt
    (_context :
      ValidatedNumericalNearReturnContext System Run State Time)
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) : Prop :=
  calculation.NearReturnCalculation

def ValidatedNumericalNearReturnAt
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) : Prop :=
  context.SelectedValidatedNumericalNearReturnSemanticsAt calculation ∧
    calculation.ValidatedNumericalNearReturn

def NearReturnRouteApplicableAt
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) : Prop :=
  context.SelectedValidatedNumericalNearReturnSemanticsAt calculation ∧
    calculation.NearReturnTechnicalRouteApplicable

/-!
Structural explanation of one finite observable-neighborhood return.
Constraint satisfaction requires the exact selected calculation and complete
validated route. The distinct phenomenon contains only the actual
positive-time evolution and selected neighborhood return.
-/
def toStructuralExplanationContext
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) :
    StructuralExplanationContext
      (ValidatedNumericalNearReturnCalculationModel System Run State Time)
      (ValidatedNumericalNearReturnConstraint System Run State Time)
      (ObservableNeighborhoodNearReturnPhenomenon System State Time)
      Run where
  satisfies := fun candidate constraint regime =>
    candidate = calculation ∧
      constraint =
          calculation.selectedValidatedNumericalNearReturnConstraint ∧
        regime = calculation.run ∧
          context.NearReturnRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = calculation ∧
      phenomenon =
          calculation.selectedObservableNeighborhoodNearReturnPhenomenon ∧
        regime = calculation.run ∧
          candidate.SelectedObservableNeighborhoodNearReturnPhenomenonAt

/-- Structural explanation of the selected validated finite near return. -/
def DirectStructuralValidatedNumericalNearReturnExplanationAt
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) : Prop :=
  (context.toStructuralExplanationContext calculation).StructurallyExplains
    calculation
      calculation.selectedObservableNeighborhoodNearReturnPhenomenon
        calculation.run

/-!
Source-sensitive structural semantics. The selected calculation, common
route, and explained phenomenon agree with the ordinary projection, while
constraint satisfaction additionally requires one independently realized
paper-local numerical derivation.
-/
def toSourceSensitiveStructuralExplanationContext
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) :
    StructuralExplanationContext
      (ValidatedNumericalNearReturnCalculationModel System Run State Time)
      (ValidatedNumericalNearReturnDerivationConstraint
        System Run State Time Derivation)
      (ObservableNeighborhoodNearReturnPhenomenon System State Time)
      Run where
  satisfies := fun candidate constraint regime =>
    candidate = calculation ∧
      constraint =
          calculation.selectedValidatedNumericalNearReturnDerivationConstraint
            sourceDerivation derivationObtains ∧
        regime = calculation.run ∧
          derivationObtains sourceDerivation ∧
            context.NearReturnRouteApplicableAt candidate
  phenomenonObtains := fun candidate phenomenon regime =>
    candidate = calculation ∧
      phenomenon =
          calculation.selectedObservableNeighborhoodNearReturnPhenomenon ∧
        regime = calculation.run ∧
          candidate.SelectedObservableNeighborhoodNearReturnPhenomenonAt

/-- Source-sensitive explanation of the selected finite near return. -/
def DirectSourceStructuralValidatedNumericalNearReturnExplanationAt
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time)
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop) : Prop :=
  (context.toSourceSensitiveStructuralExplanationContext
      calculation sourceDerivation derivationObtains).StructurallyExplains
    calculation
      calculation.selectedObservableNeighborhoodNearReturnPhenomenon
        calculation.run

def EstablishedValidatedNumericalNearReturnAt
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) : Prop :=
  context.SelectedValidatedNumericalNearReturnSemanticsAt calculation ∧
    calculation.NonvacuousValidatedNumericalNearReturnAt

theorem established_near_return_iff_selected_nonvacuous
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) :
    context.EstablishedValidatedNumericalNearReturnAt calculation ↔
      context.SelectedValidatedNumericalNearReturnSemanticsAt calculation ∧
        calculation.NonvacuousValidatedNumericalNearReturnAt :=
  Iff.rfl

def SelectedNearReturnResultAt
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) : Prop :=
  context.SelectedValidatedNumericalNearReturnSemanticsAt calculation ∧
    calculation.SelectedNearReturnResult

/--
The pre-calculation content of a selected near-return model: all retained
semantics are exactly those of the context and the selected system, run,
initial state, return time, return criterion, and regime satisfy the declared
setup. No
protocol, validation, reliability, evolution result, neighborhood return, or
established result is included.
-/
def SelectedValidatedNumericalNearReturnSetupAt
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) : Prop :=
  context.SelectedValidatedNumericalNearReturnSemanticsAt calculation ∧
    calculation.NumericalNearReturnSetup

def ValidatedNumericalNearReturnClaimHoldsAt
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time)
    (claim : ValidatedNumericalNearReturnClaim) : Prop :=
  match claim with
  | .selectedValidatedNearReturnSemantics =>
      context.SelectedValidatedNumericalNearReturnSemanticsAt calculation
  | .selectedReturnObservableNeighborhood =>
      calculation.returnObservableNeighborhoodSelectedForRun
        calculation.run calculation.returnObservableNeighborhood
  | .selectedNearReturnSetup =>
      calculation.NumericalNearReturnSetup
  | .numericalProtocol =>
      calculation.numericalProtocol calculation.run
  | .validationChecksPass =>
      calculation.validationChecksPass calculation.run
  | .reliableForReturnObservable =>
      calculation.reliableForReturnObservable
        calculation.run calculation.returnObservableNeighborhood
  | .returnEvolution =>
      (calculation.evolution calculation.system).evolves
        calculation.returnTime calculation.initialState
          calculation.finalState
  | .finalStateNearInitial =>
      calculation.returnObservableNeighborhood
        calculation.initialState calculation.finalState
  | .observableNearRecurrence =>
      (calculation.evolution calculation.system).NearRecursAt
        calculation.returnObservableNeighborhood
        calculation.returnTime calculation.initialState
  | .nonvacuousValidatedNumericalNearReturn =>
      calculation.NonvacuousValidatedNumericalNearReturnAt
  | .establishedValidatedNumericalNearReturn =>
      context.EstablishedValidatedNumericalNearReturnAt calculation

def toTheoryModelContext
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ValidatedNumericalNearReturnInterpretation
        Theory World System Run State Time) :
    TheoryModelContext
      (ValidatedNumericalNearReturnWorld
        World System Run State Time)
      (ValidatedNumericalNearReturnTheory
        Theory System Run State Time)
      (ValidatedNumericalNearReturnCalculationModel
        System Run State Time)
      ValidatedNumericalNearReturnClaim
      Unit where
  modelOf calculation theory :=
    theory.calculation = calculation ∧
      context.SelectedValidatedNumericalNearReturnSetupAt calculation ∧
        interpretation.theoryUsesValidatedNearReturnModel
          theory.theory calculation
  represents calculation world _scope :=
    world.calculation = calculation ∧
      context.SelectedValidatedNumericalNearReturnSetupAt calculation ∧
        interpretation.validatedNearReturnModelRepresentsWorld
          calculation world.world
  modelEntails calculation claim _scope :=
    context.SelectedValidatedNumericalNearReturnSemanticsAt calculation ∧
      context.ValidatedNumericalNearReturnClaimHoldsAt calculation claim
  theoryEntails theory claim _scope :=
    interpretation.theoryUsesValidatedNearReturnModel
        theory.theory theory.calculation ∧
      interpretation.theoryClaim
        theory.theory theory.calculation claim
  trueIn world claim _scope :=
    interpretation.validatedNearReturnModelRepresentsWorld
        world.calculation world.world ∧
      interpretation.physicalClaim
        world.world world.calculation claim

def TheoryModelGroundingAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ValidatedNumericalNearReturnInterpretation
        Theory World System Run State Time)
    (theory : Theory)
    (world : World)
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) : Prop :=
  (context.toTheoryModelContext interpretation
    |>.ModelConclusionsTransferToTheory
      calculation
      (validatedNumericalNearReturnTheoryAt theory calculation)
      ()) ∧
    (context.toTheoryModelContext interpretation
    |>.ModelConclusionsAreWorldSound
      calculation
      (validatedNumericalNearReturnWorldAt world calculation)
      ())

def TheoryModelGroundedValidatedNumericalNearReturnAt
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ValidatedNumericalNearReturnInterpretation
        Theory World System Run State Time)
    (theory : Theory)
    (world : World)
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) : Prop :=
  context.EstablishedValidatedNumericalNearReturnAt calculation ∧
    context.TheoryModelGroundingAt
      interpretation theory world calculation

theorem setup_validation_and_return_calculation_make_route_applicable
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (selected :
      context.SelectedValidatedNumericalNearReturnSemanticsAt calculation)
    (setup : context.NumericalNearReturnSetupAt calculation)
    (protocol : calculation.numericalProtocol calculation.run)
    (validation : context.ValidationCalculationAt calculation)
    (interpretation :
      context.ValidationInterpretationBridgeAt calculation)
    (returnCalculation :
      context.NearReturnCalculationAt calculation) :
    context.NearReturnRouteApplicableAt calculation :=
  ⟨selected, setup, protocol, validation, interpretation, returnCalculation⟩

theorem applicable_route_establishes_validated_numerical_near_return
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (applicable :
      context.NearReturnRouteApplicableAt calculation) :
    context.EstablishedValidatedNumericalNearReturnAt calculation := by
  rcases applicable with
    ⟨selected, setup, protocol, validation, interpretation,
      returnCalculation⟩
  have checks := validation protocol
  have reliable := interpretation protocol checks
  have selectedResult := returnCalculation reliable
  exact
    ⟨selected, setup, protocol, checks, reliable,
      selectedResult.1, selectedResult.2⟩

/-- The complete route exhibits the selected positive-time near return. -/
theorem applicable_route_exhibits_selected_observable_near_return_phenomenon
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (applicable : context.NearReturnRouteApplicableAt calculation) :
    calculation.SelectedObservableNeighborhoodNearReturnPhenomenonAt := by
  rcases applicable with
    ⟨_selected, setup, protocol, validation, interpretation,
      returnCalculation⟩
  have checks := validation protocol
  have reliable := interpretation protocol checks
  have result := returnCalculation reliable
  exact ⟨setup.2.2.2.2.2, result.1, result.2⟩

/-!
The complete validated route structurally explains the selected finite near
return without consuming the output-led established endpoint.
-/
theorem applicable_route_realizes_structural_validated_numerical_near_return_explanation
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (applicable : context.NearReturnRouteApplicableAt calculation) :
    context.DirectStructuralValidatedNumericalNearReturnExplanationAt
      calculation := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toStructuralExplanationContext calculation)
    calculation calculation.selectedValidatedNumericalNearReturnConstraint
      calculation.selectedObservableNeighborhoodNearReturnPhenomenon
        calculation.run
  · exact ⟨rfl, rfl, rfl, applicable⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _selectedConstraint, _selectedRegime, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_selected_observable_near_return_phenomenon
            candidateRoute⟩

/-!
A realized paper-local derivation and complete applicable route yield the
source-sensitive structural explanation directly. Neither an established
near-return endpoint nor the ordinary explanation is consumed.
-/
theorem
    source_derivation_and_applicable_route_realize_source_structural_validated_numerical_near_return_explanation
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    {Derivation : Type uDerivation}
    (sourceDerivation : Derivation)
    (derivationObtains : Derivation -> Prop)
    (sourceRealized : derivationObtains sourceDerivation)
    (applicable : context.NearReturnRouteApplicableAt calculation) :
    context.DirectSourceStructuralValidatedNumericalNearReturnExplanationAt
      calculation sourceDerivation derivationObtains := by
  apply satisfied_necessitating_constraint_yields_structural_explanation
    (context.toSourceSensitiveStructuralExplanationContext
      calculation sourceDerivation derivationObtains)
    calculation
      (calculation
        |>.selectedValidatedNumericalNearReturnDerivationConstraint
          sourceDerivation derivationObtains)
      calculation.selectedObservableNeighborhoodNearReturnPhenomenon
        calculation.run
  · exact ⟨rfl, rfl, rfl, sourceRealized, applicable⟩
  · intro candidate satisfied
    rcases satisfied with
      ⟨rfl, _selectedConstraint, _selectedRegime, _source, candidateRoute⟩
    exact
      ⟨rfl, rfl, rfl,
        context
          |>.applicable_route_exhibits_selected_observable_near_return_phenomenon
            candidateRoute⟩

/-- A source-sensitive explanation exposes its paper-local derivation. -/
theorem source_structural_near_return_explanation_exposes_derivation
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralValidatedNumericalNearReturnExplanationAt
        calculation sourceDerivation derivationObtains) :
    derivationObtains sourceDerivation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact satisfied.2.2.2.1

/-- Source-sensitive explanation entails the ordinary explanation. -/
theorem source_structural_near_return_explanation_entails_ordinary_explanation
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    {Derivation : Type uDerivation}
    {sourceDerivation : Derivation}
    {derivationObtains : Derivation -> Prop}
    (explanation :
      context.DirectSourceStructuralValidatedNumericalNearReturnExplanationAt
        calculation sourceDerivation derivationObtains) :
    context.DirectStructuralValidatedNumericalNearReturnExplanationAt
      calculation := by
  rcases explanation with ⟨_constraint, satisfied, _necessitates⟩
  exact
    context
      |>.applicable_route_realizes_structural_validated_numerical_near_return_explanation
        satisfied.2.2.2.2

/-- Structural explanation entails the selected near-return phenomenon. -/
theorem structural_near_return_explanation_entails_selected_phenomenon
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (explanation :
      context.DirectStructuralValidatedNumericalNearReturnExplanationAt
        calculation) :
    calculation.SelectedObservableNeighborhoodNearReturnPhenomenonAt := by
  have obtains :=
    structural_explanation_entails_explained_phenomenon
      (context.toStructuralExplanationContext calculation) calculation
        calculation.selectedObservableNeighborhoodNearReturnPhenomenon
          calculation.run explanation
  exact obtains.2.2.2

theorem established_near_return_exposes_complete_route
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (established :
      context.EstablishedValidatedNumericalNearReturnAt calculation) :
    context.NearReturnRouteApplicableAt calculation := by
  rcases established with
    ⟨selected, setup, protocol, checks, reliable, evolution, nearReturn⟩
  exact
    ⟨selected, setup, protocol, (fun _protocol => checks),
      (fun _protocol _checks => reliable),
      (fun _reliable => ⟨evolution, nearReturn⟩)⟩

theorem established_near_return_exhibits_nonvacuous_validated_numerical_near_return
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (established :
      context.EstablishedValidatedNumericalNearReturnAt calculation) :
    calculation.NonvacuousValidatedNumericalNearReturnAt :=
  established.2

theorem established_near_return_exposes_selected_result_at
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (established :
      context.EstablishedValidatedNumericalNearReturnAt calculation) :
    context.SelectedNearReturnResultAt calculation :=
  ⟨established.1, established.2.2.2.2.2.1,
    established.2.2.2.2.2.2⟩

theorem established_result_and_grounding_establish_grounded_near_return
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ValidatedNumericalNearReturnInterpretation
        Theory World System Run State Time)
    {theory : Theory}
    {world : World}
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (established :
      context.EstablishedValidatedNumericalNearReturnAt calculation)
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world calculation) :
    context.TheoryModelGroundedValidatedNumericalNearReturnAt
      interpretation theory world calculation :=
  ⟨established, grounding⟩

theorem established_near_return_realizes_every_shared_claim
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (established :
      context.EstablishedValidatedNumericalNearReturnAt calculation) :
    ∀ claim,
      context.ValidatedNumericalNearReturnClaimHoldsAt
        calculation
        claim := by
  intro claim
  cases claim with
  | selectedValidatedNearReturnSemantics => exact established.1
  | selectedReturnObservableNeighborhood =>
      exact established.2.1.2.2.2.2.1
  | selectedNearReturnSetup =>
      exact established.2.1
  | numericalProtocol => exact established.2.2.1
  | validationChecksPass => exact established.2.2.2.1
  | reliableForReturnObservable => exact established.2.2.2.2.1
  | returnEvolution => exact established.2.2.2.2.2.1
  | finalStateNearInitial => exact established.2.2.2.2.2.2
  | observableNearRecurrence =>
      exact
        ⟨established.2.1.2.2.2.2.2,
          ⟨calculation.finalState, established.2.2.2.2.2.1,
            established.2.2.2.2.2.2⟩⟩
  | nonvacuousValidatedNumericalNearReturn =>
      exact established.2
  | establishedValidatedNumericalNearReturn => exact established

/--
Ground an exactly selected near-return model from paper-local theory use,
world representation, and explicit claim-transfer bridges. The exact physical
setup is required here, while protocol execution, validation, reliability,
evolution, and neighborhood-return outputs remain entirely in the technical
route combined with this grounding later.
-/
theorem theory_model_inputs_establish_grounding
    {Theory : Type uTheory}
    {World : Type uWorld}
    (interpretation :
      ValidatedNumericalNearReturnInterpretation
        Theory World System Run State Time)
    {theory : Theory}
    {world : World}
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (selectedSetup :
      context.SelectedValidatedNumericalNearReturnSetupAt calculation)
    (theoryUses :
      interpretation.theoryUsesValidatedNearReturnModel
        theory calculation)
    (represents :
      interpretation.validatedNearReturnModelRepresentsWorld
        calculation world)
    (theoryTransfer :
      ∀ claim,
        context.ValidatedNumericalNearReturnClaimHoldsAt calculation claim →
          interpretation.theoryClaim theory calculation claim)
    (physicalTransfer :
      ∀ claim,
        context.ValidatedNumericalNearReturnClaimHoldsAt calculation claim →
          interpretation.physicalClaim world calculation claim) :
    context.TheoryModelGroundingAt
      interpretation theory world calculation := by
  let semantics := context.toTheoryModelContext interpretation
  change
    semantics.ModelConclusionsTransferToTheory calculation
        (validatedNumericalNearReturnTheoryAt theory calculation) () ∧
      semantics.ModelConclusionsAreWorldSound calculation
        (validatedNumericalNearReturnWorldAt world calculation) ()
  constructor
  · constructor
    · exact ⟨rfl, selectedSetup, theoryUses⟩
    · intro claim modelClaim
      exact ⟨theoryUses, theoryTransfer claim modelClaim.2⟩
  · constructor
    · exact ⟨rfl, selectedSetup, represents⟩
    · intro claim modelClaim
      exact ⟨represents, physicalTransfer claim modelClaim.2⟩

theorem theory_model_grounding_exposes_selected_near_return_setup
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ValidatedNumericalNearReturnInterpretation
        Theory World System Run State Time}
    {theory : Theory}
    {world : World}
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (grounding :
      context.TheoryModelGroundingAt
        interpretation theory world calculation) :
    context.SelectedValidatedNumericalNearReturnSetupAt calculation :=
  grounding.1.1.2.1

theorem grounded_near_return_exposes_complete_technical_route
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ValidatedNumericalNearReturnInterpretation
        Theory World System Run State Time}
    {theory : Theory}
    {world : World}
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (grounded :
      context.TheoryModelGroundedValidatedNumericalNearReturnAt
        interpretation theory world calculation) :
    context.NearReturnRouteApplicableAt calculation :=
  context.established_near_return_exposes_complete_route grounded.1

theorem grounded_near_return_exposes_selected_result
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ValidatedNumericalNearReturnInterpretation
        Theory World System Run State Time}
    {theory : Theory}
    {world : World}
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (grounded :
      context.TheoryModelGroundedValidatedNumericalNearReturnAt
        interpretation theory world calculation) :
    context.SelectedNearReturnResultAt calculation :=
  context.established_near_return_exposes_selected_result_at grounded.1

theorem grounded_near_return_exposes_theory_and_world_bridges
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ValidatedNumericalNearReturnInterpretation
        Theory World System Run State Time}
    {theory : Theory}
    {world : World}
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (grounded :
      context.TheoryModelGroundedValidatedNumericalNearReturnAt
        interpretation theory world calculation) :
    context.TheoryModelGroundingAt
      interpretation theory world calculation :=
  grounded.2

theorem grounded_near_return_transfers_all_claims_to_theory_and_world
    {Theory : Type uTheory}
    {World : Type uWorld}
    {interpretation :
      ValidatedNumericalNearReturnInterpretation
        Theory World System Run State Time}
    {theory : Theory}
    {world : World}
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (grounded :
      context.TheoryModelGroundedValidatedNumericalNearReturnAt
        interpretation theory world calculation) :
    ∀ claim,
      (context.toTheoryModelContext interpretation
        |>.theoryEntails
          (validatedNumericalNearReturnTheoryAt theory calculation)
          claim ()) ∧
        (context.toTheoryModelContext interpretation
        |>.trueIn
          (validatedNumericalNearReturnWorldAt world calculation)
          claim ()) := by
  intro claim
  have modelConclusion :
      context.toTheoryModelContext interpretation
        |>.modelEntails calculation claim () := by
    exact
      ⟨grounded.1.1,
        context
          |>.established_near_return_realizes_every_shared_claim
            grounded.1 claim⟩
  exact
    ⟨model_conclusion_transfers_to_theory_through_soundness_bridge
        (context.toTheoryModelContext interpretation)
        calculation
        (validatedNumericalNearReturnTheoryAt theory calculation)
        claim () modelConclusion grounded.2.1,
      model_conclusion_transfers_to_world_through_representation_bridge
        (context.toTheoryModelContext interpretation)
        calculation
        (validatedNumericalNearReturnWorldAt world calculation)
        claim () modelConclusion grounded.2.2⟩

theorem established_near_return_exposes_complete_setup
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (established :
      context.EstablishedValidatedNumericalNearReturnAt calculation) :
    context.NumericalNearReturnSetupAt calculation :=
  established.2.1

theorem established_near_return_exposes_validation_calculation
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (established :
      context.EstablishedValidatedNumericalNearReturnAt calculation) :
    context.ValidationCalculationAt calculation :=
  fun _protocol => established.2.2.2.1

theorem established_near_return_exposes_validation_interpretation
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (established :
      context.EstablishedValidatedNumericalNearReturnAt calculation) :
    context.ValidationInterpretationBridgeAt calculation :=
  fun _protocol _checks => established.2.2.2.2.1

theorem established_near_return_exposes_return_calculation
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (established :
      context.EstablishedValidatedNumericalNearReturnAt calculation) :
    context.NearReturnCalculationAt calculation :=
  fun _reliable =>
    ⟨established.2.2.2.2.2.1, established.2.2.2.2.2.2⟩

theorem established_near_return_exposes_validation
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (established :
      context.EstablishedValidatedNumericalNearReturnAt calculation) :
    calculation.validationChecksPass calculation.run ∧
      calculation.reliableForReturnObservable
        calculation.run calculation.returnObservableNeighborhood :=
  ⟨established.2.2.2.1, established.2.2.2.2.1⟩

theorem established_near_return_exposes_selected_return_observable
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (established :
      context.EstablishedValidatedNumericalNearReturnAt calculation) :
    calculation.returnObservableNeighborhoodSelectedForRun
      calculation.run calculation.returnObservableNeighborhood :=
  established.2.1.2.2.2.2.1

theorem established_near_return_is_observable_near_recurrence
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (established :
      context.EstablishedValidatedNumericalNearReturnAt calculation) :
    (calculation.evolution calculation.system).NearRecursAt
      calculation.returnObservableNeighborhood
      calculation.returnTime calculation.initialState :=
  ⟨established.2.1.2.2.2.2.2,
    ⟨calculation.finalState, established.2.2.2.2.2.1,
      established.2.2.2.2.2.2⟩⟩

theorem established_near_return_exposes_selected_result
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (established :
      context.EstablishedValidatedNumericalNearReturnAt calculation) :
    ∃ finalState,
      (calculation.evolution calculation.system).evolves
          calculation.returnTime calculation.initialState finalState ∧
        calculation.returnObservableNeighborhood
          calculation.initialState finalState := by
  exact
    ⟨calculation.finalState, established.2.2.2.2.2.1,
      established.2.2.2.2.2.2⟩

theorem established_near_return_exposes_validated_result
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (established :
      context.EstablishedValidatedNumericalNearReturnAt calculation) :
    context.ValidatedNumericalNearReturnAt calculation :=
  ⟨established.1, established.2.1,
    established.2.2.1, established.2.2.2.1,
    established.2.2.2.2.1,
    ⟨established.2.1.2.2.2.2.2,
      ⟨calculation.finalState, established.2.2.2.2.2.1,
        established.2.2.2.2.2.2⟩⟩⟩

def validatedNumericalPredictionModelAt
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time) :
    ValidatedNumericalCalculationModel
      System Run Run (State → State → Prop) State :=
  context.toValidatedNumericalPredictionContext.calculationModelAt
    calculation.system calculation.run calculation.run
      calculation.returnObservableNeighborhood
      calculation.finalState

theorem validated_numerical_prediction_model_selects_return_observable
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (selected :
      context.SelectedValidatedNumericalNearReturnSemanticsAt calculation) :
    (context.validatedNumericalPredictionModelAt calculation).observable =
      context.selectedReturnObservableNeighborhood := by
  change calculation.returnObservableNeighborhood =
    context.selectedReturnObservableNeighborhood
  exact
    (context.selected_semantics_expose_all_retained_data selected).2.2.1

theorem near_return_route_realizes_validated_numerical_prediction_route
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (applicable :
      context.NearReturnRouteApplicableAt calculation) :
    context.toValidatedNumericalPredictionContext
      |>.RouteApplicableAt
        (context.validatedNumericalPredictionModelAt calculation) := by
  let prediction := context.toValidatedNumericalPredictionContext
  let numericalModel :=
    context.validatedNumericalPredictionModelAt calculation
  rcases applicable with
    ⟨selectedNearReturn, setup, protocol, validation, interpretation,
      returnCalculation⟩
  rcases context.selected_semantics_expose_all_retained_data
      selectedNearReturn with
    ⟨initialStateEq, returnTimeEq, returnObservableEq, evolutionEq,
      runForSystemEq, regimeValidEq, _initialSelectorEq, _returnSelectorEq,
      observableSelectionEq, protocolEq, checksEq, reliableEq⟩
  have selected :
      prediction.SelectedValidatedNumericalSemanticsAt numericalModel := by
    change
      context.validatedNumericalPredictionModelAt calculation =
        context.toValidatedNumericalPredictionContext.selectedModel
    change calculation = context.selectedModel at selectedNearReturn
    rw [selectedNearReturn]
    rfl
  have predictionSetup :
      numericalModel.NumericalPredictionSetup := by
    rcases setup with
      ⟨_initialState, _returnTime, runForSystem, regimeValid,
        _observableSelection, _positive⟩
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨rfl, ?_, ?_⟩
      · simpa [numericalModel, validatedNumericalPredictionModelAt,
          prediction, toValidatedNumericalPredictionContext,
          runForSystemEq] using runForSystem
      · simpa [numericalModel, validatedNumericalPredictionModelAt,
          prediction, toValidatedNumericalPredictionContext,
          regimeValidEq] using regimeValid
    · simpa [numericalModel, validatedNumericalPredictionModelAt,
        prediction, toValidatedNumericalPredictionContext,
        observableSelectionEq] using _observableSelection
    · refine ⟨rfl, ?_⟩
      simpa [numericalModel, validatedNumericalPredictionModelAt,
        prediction, toValidatedNumericalPredictionContext]
        using returnObservableEq
  have predictionProtocol :
      numericalModel.numericalProtocolAt
        numericalModel.system numericalModel.run numericalModel.regime := by
    refine ⟨rfl, ?_⟩
    simpa [numericalModel, validatedNumericalPredictionModelAt,
      prediction, toValidatedNumericalPredictionContext,
      protocolEq] using protocol
  have predictionValidation :
      numericalModel.ValidationCalculation := by
    intro actualProtocol
    have modelProtocol :
        calculation.numericalProtocol calculation.run := by
      simpa [numericalModel, validatedNumericalPredictionModelAt,
        prediction, toValidatedNumericalPredictionContext,
        protocolEq] using actualProtocol.2
    have modelChecks := validation modelProtocol
    exact ⟨rfl, by
      simpa [numericalModel, validatedNumericalPredictionModelAt,
        prediction, toValidatedNumericalPredictionContext,
        checksEq] using modelChecks⟩
  have predictionInterpretation :
      numericalModel.ValidationInterpretationBridge := by
    intro actualProtocol checks
    have actualProtocol' :
        calculation.numericalProtocol calculation.run := by
      simpa [numericalModel, validatedNumericalPredictionModelAt,
        prediction, toValidatedNumericalPredictionContext,
        protocolEq] using actualProtocol.2
    have checks' :
        calculation.validationChecksPass calculation.run := by
      simpa [numericalModel, validatedNumericalPredictionModelAt,
        prediction, toValidatedNumericalPredictionContext,
        checksEq] using checks.2
    exact ⟨rfl, by
      simpa [numericalModel, validatedNumericalPredictionModelAt,
        prediction, toValidatedNumericalPredictionContext]
        using returnObservableEq,
      by
        simpa [numericalModel, validatedNumericalPredictionModelAt,
          prediction, toValidatedNumericalPredictionContext,
          reliableEq]
          using interpretation actualProtocol' checks'⟩
  have predictionCalculation :
      numericalModel.PredictionCalculation := by
    intro reliable
    have modelReliable :
        calculation.reliableForReturnObservable
          calculation.run calculation.returnObservableNeighborhood := by
      simpa [numericalModel, validatedNumericalPredictionModelAt,
        prediction, toValidatedNumericalPredictionContext,
        reliableEq] using reliable.2.2
    have selectedOutput := returnCalculation modelReliable
    have result :
        (context.evolution calculation.system).evolves
            (context.returnTime calculation.run)
              (context.initialState calculation.run)
                calculation.finalState ∧
          calculation.returnObservableNeighborhood
            (context.initialState calculation.run)
              calculation.finalState := by
      simpa [evolutionEq, returnTimeEq, initialStateEq] using
        selectedOutput
    exact ⟨⟨rfl, result⟩, ⟨rfl, result⟩⟩
  have predictionInterpretationBridge :
      numericalModel.PredictionInterpretationBridge := by
    intro _calculation representation
    exact representation.2
  exact
    prediction.setup_calculations_and_bridges_make_route_applicable
      selected predictionSetup predictionProtocol predictionValidation
        predictionInterpretation predictionCalculation
          predictionInterpretationBridge

theorem near_return_route_establishes_validated_numerical_prediction
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (applicable :
      context.NearReturnRouteApplicableAt calculation) :
    context.toValidatedNumericalPredictionContext
      |>.EstablishedValidatedNumericalPredictionAt
        (context.validatedNumericalPredictionModelAt calculation) :=
  context.toValidatedNumericalPredictionContext
    |>.applicable_route_establishes_validated_numerical_prediction
      (context
        |>.near_return_route_realizes_validated_numerical_prediction_route
          applicable)

theorem established_near_return_realizes_validated_numerical_prediction
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (established :
      context.EstablishedValidatedNumericalNearReturnAt calculation) :
    context.toValidatedNumericalPredictionContext
      |>.EstablishedValidatedNumericalPredictionAt
        (context.validatedNumericalPredictionModelAt calculation) :=
  context.near_return_route_establishes_validated_numerical_prediction
    (context.established_near_return_exposes_complete_route established)

/-- The narrower positive-time near-return result preserves every inhabited
relation in the lower-level validated numerical-prediction result. -/
theorem established_near_return_exhibits_nonvacuous_validated_numerical_prediction
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (established :
      context.EstablishedValidatedNumericalNearReturnAt calculation) :
    (context.validatedNumericalPredictionModelAt calculation)
      |>.NonvacuousValidatedNumericalPredictionAt :=
  context.toValidatedNumericalPredictionContext
    |>.established_prediction_exhibits_nonvacuous_route
      (context.established_near_return_realizes_validated_numerical_prediction
        established)

/--
Source-sensitive near return retains the exactly selected lower-level
numerical-prediction model, the exactly selected positive-time return model,
their actual model identity, the inhabited near-return result, separately
sourced numerical-prediction and near-return explanations, and an additional
paper-local joining derivation. Agreement on a finite neighborhood return
cannot identify FPU's fixed-endpoint modal-energy computation with the
periodic KdV soliton-focusing argument.
-/
def SourceSensitivePredictionSupportedNumericalNearReturnAt
    (predictionModel :
      ValidatedNumericalCalculationModel
        System Run Run (State → State → Prop) State)
    (calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time)
    {PredictionDerivation ReturnDerivation HandoffDerivation :
      Type uDerivation}
    (predictionSource : PredictionDerivation)
    (predictionObtains : PredictionDerivation → Prop)
    (returnSource : ReturnDerivation)
    (returnObtains : ReturnDerivation → Prop)
    (handoffSource : HandoffDerivation)
    (handoffObtains : HandoffDerivation → Prop) : Prop :=
  (context.toValidatedNumericalPredictionContext
      |>.SelectedValidatedNumericalSemanticsAt predictionModel) ∧
    context.SelectedValidatedNumericalNearReturnSemanticsAt calculation ∧
      predictionModel =
          context.validatedNumericalPredictionModelAt calculation ∧
        calculation.NonvacuousValidatedNumericalNearReturnAt ∧
          (context.toValidatedNumericalPredictionContext
            |>.DirectSourceStructuralValidatedNumericalPredictionExplanationAt
              predictionModel predictionSource predictionObtains) ∧
            context.DirectSourceStructuralValidatedNumericalNearReturnExplanationAt
                calculation returnSource returnObtains ∧
              handoffObtains handoffSource

/-- Independently sourced numerical and return explanations require a join. -/
theorem
    source_explanations_and_handoff_derivation_realize_source_sensitive_numerical_near_return
    {predictionModel :
      ValidatedNumericalCalculationModel
        System Run Run (State → State → Prop) State}
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    {PredictionDerivation ReturnDerivation HandoffDerivation :
      Type uDerivation}
    (predictionSource : PredictionDerivation)
    (predictionObtains : PredictionDerivation → Prop)
    (returnSource : ReturnDerivation)
    (returnObtains : ReturnDerivation → Prop)
    (handoffSource : HandoffDerivation)
    (handoffObtains : HandoffDerivation → Prop)
    (selectedPrediction :
      context.toValidatedNumericalPredictionContext
        |>.SelectedValidatedNumericalSemanticsAt predictionModel)
    (selectedReturn :
      context.SelectedValidatedNumericalNearReturnSemanticsAt calculation)
    (samePrediction :
      predictionModel =
        context.validatedNumericalPredictionModelAt calculation)
    (nearReturn : calculation.NonvacuousValidatedNumericalNearReturnAt)
    (predictionExplanation :
      context.toValidatedNumericalPredictionContext
        |>.DirectSourceStructuralValidatedNumericalPredictionExplanationAt
          predictionModel predictionSource predictionObtains)
    (returnExplanation :
      context.DirectSourceStructuralValidatedNumericalNearReturnExplanationAt
        calculation returnSource returnObtains)
    (handoff : handoffObtains handoffSource) :
    context.SourceSensitivePredictionSupportedNumericalNearReturnAt
      predictionModel calculation predictionSource predictionObtains
        returnSource returnObtains handoffSource handoffObtains :=
  ⟨selectedPrediction, selectedReturn, samePrediction, nearReturn,
    predictionExplanation, returnExplanation, handoff⟩

/-- The checked numerical prediction retains its independent source. -/
theorem source_sensitive_numerical_near_return_exposes_prediction_derivation
    {predictionModel :
      ValidatedNumericalCalculationModel
        System Run Run (State → State → Prop) State}
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    {PredictionDerivation ReturnDerivation HandoffDerivation :
      Type uDerivation}
    {predictionSource : PredictionDerivation}
    {predictionObtains : PredictionDerivation → Prop}
    {returnSource : ReturnDerivation}
    {returnObtains : ReturnDerivation → Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation → Prop}
    (composition :
      context.SourceSensitivePredictionSupportedNumericalNearReturnAt
        predictionModel calculation predictionSource predictionObtains
          returnSource returnObtains handoffSource handoffObtains) :
    predictionObtains predictionSource :=
  context.toValidatedNumericalPredictionContext
    |>.source_structural_validated_numerical_prediction_explanation_exposes_derivation
      composition.2.2.2.2.1

/-- The positive-time observable return retains its independent source. -/
theorem source_sensitive_numerical_near_return_exposes_return_derivation
    {predictionModel :
      ValidatedNumericalCalculationModel
        System Run Run (State → State → Prop) State}
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    {PredictionDerivation ReturnDerivation HandoffDerivation :
      Type uDerivation}
    {predictionSource : PredictionDerivation}
    {predictionObtains : PredictionDerivation → Prop}
    {returnSource : ReturnDerivation}
    {returnObtains : ReturnDerivation → Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation → Prop}
    (composition :
      context.SourceSensitivePredictionSupportedNumericalNearReturnAt
        predictionModel calculation predictionSource predictionObtains
          returnSource returnObtains handoffSource handoffObtains) :
    returnObtains returnSource :=
  context.source_structural_near_return_explanation_exposes_derivation
    composition.2.2.2.2.2.1

/-- Completing both sourced children cannot manufacture their missing join. -/
theorem source_sensitive_numerical_near_return_exposes_handoff_derivation
    {predictionModel :
      ValidatedNumericalCalculationModel
        System Run Run (State → State → Prop) State}
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    {PredictionDerivation ReturnDerivation HandoffDerivation :
      Type uDerivation}
    {predictionSource : PredictionDerivation}
    {predictionObtains : PredictionDerivation → Prop}
    {returnSource : ReturnDerivation}
    {returnObtains : ReturnDerivation → Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation → Prop}
    (composition :
      context.SourceSensitivePredictionSupportedNumericalNearReturnAt
        predictionModel calculation predictionSource predictionObtains
          returnSource returnObtains handoffSource handoffObtains) :
    handoffObtains handoffSource :=
  composition.2.2.2.2.2.2

/-- Historical provenance strengthens the inhabited finite near-return result. -/
theorem source_sensitive_numerical_near_return_entails_nonvacuous_composition
    {predictionModel :
      ValidatedNumericalCalculationModel
        System Run Run (State → State → Prop) State}
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    {PredictionDerivation ReturnDerivation HandoffDerivation :
      Type uDerivation}
    {predictionSource : PredictionDerivation}
    {predictionObtains : PredictionDerivation → Prop}
    {returnSource : ReturnDerivation}
    {returnObtains : ReturnDerivation → Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation → Prop}
    (composition :
      context.SourceSensitivePredictionSupportedNumericalNearReturnAt
        predictionModel calculation predictionSource predictionObtains
          returnSource returnObtains handoffSource handoffObtains) :
    calculation.NonvacuousValidatedNumericalNearReturnAt :=
  composition.2.2.2.1

/-- The sourced return also retains its inhabited selected prediction child. -/
theorem source_sensitive_numerical_near_return_exposes_nonvacuous_prediction
    {predictionModel :
      ValidatedNumericalCalculationModel
        System Run Run (State → State → Prop) State}
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    {PredictionDerivation ReturnDerivation HandoffDerivation :
      Type uDerivation}
    {predictionSource : PredictionDerivation}
    {predictionObtains : PredictionDerivation → Prop}
    {returnSource : ReturnDerivation}
    {returnObtains : ReturnDerivation → Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation → Prop}
    (composition :
      context.SourceSensitivePredictionSupportedNumericalNearReturnAt
        predictionModel calculation predictionSource predictionObtains
          returnSource returnObtains handoffSource handoffObtains) :
    predictionModel.NonvacuousValidatedNumericalPredictionAt := by
  rw [composition.2.2.1]
  exact
    context
      |>.established_near_return_exhibits_nonvacuous_validated_numerical_prediction
        ⟨composition.2.1, composition.2.2.2.1⟩

/--
The exact selected system/run, declared regime and observable neighborhood,
positive time, actual protocol, passed checks, observable-specific
reliability, selected final-state evolution, and finite near return all
remain visible. No exact state recurrence or asymptotic claim is inferred.
-/
theorem
    source_sensitive_numerical_near_return_retains_run_validation_observable_and_evolution
    {predictionModel :
      ValidatedNumericalCalculationModel
        System Run Run (State → State → Prop) State}
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    {PredictionDerivation ReturnDerivation HandoffDerivation :
      Type uDerivation}
    {predictionSource : PredictionDerivation}
    {predictionObtains : PredictionDerivation → Prop}
    {returnSource : ReturnDerivation}
    {returnObtains : ReturnDerivation → Prop}
    {handoffSource : HandoffDerivation}
    {handoffObtains : HandoffDerivation → Prop}
    (composition :
      context.SourceSensitivePredictionSupportedNumericalNearReturnAt
        predictionModel calculation predictionSource predictionObtains
          returnSource returnObtains handoffSource handoffObtains) :
    calculation.runForSystem calculation.system calculation.run ∧
      calculation.regimeValidForRun calculation.system calculation.run ∧
        calculation.returnObservableNeighborhoodSelectedForRun
            calculation.run calculation.returnObservableNeighborhood ∧
          (calculation.evolution calculation.system).positiveTime
              calculation.returnTime ∧
            calculation.numericalProtocol calculation.run ∧
              calculation.validationChecksPass calculation.run ∧
                calculation.reliableForReturnObservable
                    calculation.run calculation.returnObservableNeighborhood ∧
                  (calculation.evolution calculation.system).evolves
                      calculation.returnTime calculation.initialState
                        calculation.finalState ∧
                    calculation.returnObservableNeighborhood
                      calculation.initialState calculation.finalState := by
  rcases composition.2.2.2.1 with
    ⟨⟨_initial, _time, systemRun, regime, observable, positive⟩,
      protocol, checks, reliable, evolution, near⟩
  exact
    ⟨systemRun, regime, observable, positive,
      protocol, checks, reliable, evolution, near⟩

theorem selected_near_return_result_realizes_selected_numerical_result
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (selectedResult :
      context.SelectedNearReturnResultAt calculation) :
    context.toValidatedNumericalPredictionContext
      |>.SelectedNumericalResultAt
        (context.validatedNumericalPredictionModelAt calculation) := by
  rcases selectedResult with ⟨selected, evolution, nearReturn⟩
  rcases context.selected_semantics_expose_all_retained_data selected with
    ⟨initialStateEq, returnTimeEq, _returnObservableEq, evolutionEq,
      _runForSystemEq, _regimeValidEq, _initialSelectorEq,
      _returnSelectorEq, _observableSelectionEq, _protocolEq, _checksEq,
      _reliableEq⟩
  have result :
      (context.evolution calculation.system).evolves
          (context.returnTime calculation.run)
            (context.initialState calculation.run) calculation.finalState ∧
        calculation.returnObservableNeighborhood
          (context.initialState calculation.run) calculation.finalState := by
    simpa [evolutionEq, returnTimeEq, initialStateEq] using
      And.intro evolution nearReturn
  have selectedPrediction :
      context.toValidatedNumericalPredictionContext
        |>.SelectedValidatedNumericalSemanticsAt
          (context.validatedNumericalPredictionModelAt calculation) := by
    change
      context.validatedNumericalPredictionModelAt calculation =
        context.toValidatedNumericalPredictionContext.selectedModel
    change calculation = context.selectedModel at selected
    rw [selected]
    rfl
  exact
    ⟨selectedPrediction, ⟨rfl, result⟩, ⟨rfl, result⟩, result⟩

theorem established_near_return_and_selected_result_realize_validated_numerical_prediction
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (established :
      context.EstablishedValidatedNumericalNearReturnAt calculation)
    (_selectedResult :
      context.SelectedNearReturnResultAt calculation) :
    (context.toValidatedNumericalPredictionContext
        |>.EstablishedValidatedNumericalPredictionAt
          (context.validatedNumericalPredictionModelAt calculation)) ∧
      (context.toValidatedNumericalPredictionContext
        |>.SelectedNumericalResultAt
          (context.validatedNumericalPredictionModelAt calculation)) :=
  ⟨context.established_near_return_realizes_validated_numerical_prediction
      established,
    context.selected_near_return_result_realizes_selected_numerical_result
      (context.established_near_return_exposes_selected_result_at established)⟩

theorem established_near_return_realizes_validated_numerical_prediction_output
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (established :
      context.EstablishedValidatedNumericalNearReturnAt calculation) :
    (context.toValidatedNumericalPredictionContext
        |>.EstablishedValidatedNumericalPredictionAt
          (context.validatedNumericalPredictionModelAt calculation)) ∧
      (context.toValidatedNumericalPredictionContext
        |>.SelectedNumericalResultAt
          (context.validatedNumericalPredictionModelAt calculation)) :=
  context.established_near_return_and_selected_result_realize_validated_numerical_prediction
    established
    (context.established_near_return_exposes_selected_result_at established)

theorem established_near_return_and_selected_result_realize_every_shared_numerical_claim
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (established :
      context.EstablishedValidatedNumericalNearReturnAt calculation)
    (_selectedResult :
      context.SelectedNearReturnResultAt calculation) :
    ∀ claim,
      context.toValidatedNumericalPredictionContext
        |>.ValidatedNumericalClaimHoldsAt
          (context.validatedNumericalPredictionModelAt calculation)
          claim :=
  context.toValidatedNumericalPredictionContext
    |>.established_prediction_realizes_every_shared_claim
      (context.established_near_return_realizes_validated_numerical_prediction
        established)

theorem established_near_return_realizes_every_shared_numerical_claim
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (established :
      context.EstablishedValidatedNumericalNearReturnAt calculation) :
    ∀ claim,
      context.toValidatedNumericalPredictionContext
        |>.ValidatedNumericalClaimHoldsAt
          (context.validatedNumericalPredictionModelAt calculation)
          claim :=
  context.toValidatedNumericalPredictionContext
    |>.established_prediction_realizes_every_shared_claim
      (context.established_near_return_realizes_validated_numerical_prediction
        established)

theorem setup_validation_and_return_calculation_establish_near_return
    {calculation :
      ValidatedNumericalNearReturnCalculationModel
        System Run State Time}
    (selected :
      context.SelectedValidatedNumericalNearReturnSemanticsAt calculation)
    (setup : context.NumericalNearReturnSetupAt calculation)
    (protocol : calculation.numericalProtocol calculation.run)
    (validation : context.ValidationCalculationAt calculation)
    (interpretation :
      context.ValidationInterpretationBridgeAt calculation)
    (returnCalculation :
      context.NearReturnCalculationAt calculation) :
    context.ValidatedNumericalNearReturnAt calculation := by
  apply context.established_near_return_exposes_validated_result
  exact
    context.applicable_route_establishes_validated_numerical_near_return
      (context
        |>.setup_validation_and_return_calculation_make_route_applicable
          selected setup protocol validation interpretation returnCalculation)

namespace Countermodels

inductive TestRun where
  | selected
  | untested
deriving DecidableEq

inductive TestState where
  | initial
  | near
  | far
deriving DecidableEq

def protocolAndChecksWithoutInterpretation :
    ValidatedNumericalNearReturnContext
      Unit TestRun TestState Unit where
  selectedSystem := ()
  selectedRun := .selected
  selectedFinalState := .near
  selectedReturnObservableNeighborhood := fun initialPoint finalPoint =>
    initialPoint = .initial ∧ finalPoint = .near
  evolution := fun _ =>
    { evolves := fun _ initialPoint finalPoint =>
        initialPoint = .initial ∧ finalPoint = .near
      positiveTime := fun _ => True }
  runForSystem := fun _ run => run = .selected
  regimeValidForRun := fun _ run => run = .selected
  initialState := fun _ => .initial
  returnTime := fun _ => ()
  returnObservableNeighborhoodSelectedForRun := fun run _ => run = .selected
  numericalProtocol := fun _ => True
  validationChecksPass := fun _ => True
  reliableForReturnObservable := fun _ _ => False

def protocolAndChecksWithoutInterpretationModel :=
  protocolAndChecksWithoutInterpretation.selectedModel

theorem protocol_and_checks_do_not_supply_reliability_interpretation :
    protocolAndChecksWithoutInterpretationModel.numericalProtocol
        .selected ∧
      protocolAndChecksWithoutInterpretationModel.validationChecksPass
        .selected ∧
      ¬(protocolAndChecksWithoutInterpretationModel
        |>.reliableForReturnObservable .selected
          protocolAndChecksWithoutInterpretationModel.returnObservableNeighborhood) ∧
      ¬(protocolAndChecksWithoutInterpretation
        |>.NearReturnRouteApplicableAt
          protocolAndChecksWithoutInterpretationModel) ∧
      ¬(protocolAndChecksWithoutInterpretation
        |>.EstablishedValidatedNumericalNearReturnAt
          protocolAndChecksWithoutInterpretationModel) := by
  refine ⟨trivial, trivial, id, ?_, ?_⟩
  · intro applicable
    exact applicable.2.2.2.2.1 trivial trivial
  · intro established
    exact established.2.2.2.2.1

def selectedProfileNeighborhood : TestState → TestState → Prop :=
  fun initialPoint finalPoint =>
    initialPoint = .initial ∧ finalPoint = .near

def foreignExactStateNeighborhood : TestState → TestState → Prop :=
  fun initialPoint finalPoint => initialPoint = finalPoint

/--
Validation for one observable criterion cannot be spent on a different return
criterion. Before the criterion became an explicit model value, these two
roles were connected only by the name of an unindexed reliability predicate.
-/
def reliabilityForForeignObservableOnly :
    ValidatedNumericalNearReturnContext
      Unit TestRun TestState Unit where
  selectedSystem := ()
  selectedRun := .selected
  selectedFinalState := .near
  selectedReturnObservableNeighborhood := selectedProfileNeighborhood
  evolution := fun _ =>
    { evolves := fun _ initialPoint finalPoint =>
        initialPoint = .initial ∧ finalPoint = .near
      positiveTime := fun _ => True }
  runForSystem := fun _ run => run = .selected
  regimeValidForRun := fun _ run => run = .selected
  initialState := fun _ => .initial
  returnTime := fun _ => ()
  returnObservableNeighborhoodSelectedForRun := fun run observable =>
    run = .selected ∧ observable = selectedProfileNeighborhood
  numericalProtocol := fun _ => True
  validationChecksPass := fun _ => True
  reliableForReturnObservable := fun run observable =>
    run = .selected ∧ observable = foreignExactStateNeighborhood

def reliabilityForForeignObservableOnlyModel :=
  reliabilityForForeignObservableOnly.selectedModel

theorem reliability_for_one_observable_does_not_validate_another_return :
    reliabilityForForeignObservableOnlyModel.reliableForReturnObservable
        .selected foreignExactStateNeighborhood ∧
      reliabilityForForeignObservableOnlyModel.returnObservableNeighborhoodSelectedForRun
        .selected selectedProfileNeighborhood ∧
      ¬reliabilityForForeignObservableOnlyModel.reliableForReturnObservable
        .selected selectedProfileNeighborhood ∧
      ¬(reliabilityForForeignObservableOnly
        |>.NearReturnRouteApplicableAt
          reliabilityForForeignObservableOnlyModel) := by
  refine ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro selectedReliable
    have sameAtWitness :=
      congrArg
        (fun observable => observable .initial .near)
        selectedReliable.2
    have foreignNear := sameAtWitness.mp ⟨rfl, rfl⟩
    exact TestState.noConfusion foreignNear
  · intro route
    have selectedReliable := route.2.2.2.2.1 trivial trivial
    have sameAtWitness :=
      congrArg
        (fun observable => observable .initial .near)
        selectedReliable.2
    have selectedNear :
        reliabilityForForeignObservableOnlyModel.returnObservableNeighborhood
          .initial .near := ⟨rfl, rfl⟩
    have foreignNear := sameAtWitness.mp selectedNear
    exact TestState.noConfusion foreignNear

def vacuousCalculationsWithoutProtocol :
    ValidatedNumericalNearReturnContext
      Unit TestRun TestState Unit where
  selectedSystem := ()
  selectedRun := .selected
  selectedFinalState := .near
  selectedReturnObservableNeighborhood := fun _ _ => False
  evolution := fun _ =>
    { evolves := fun _ _ _ => False
      positiveTime := fun _ => True }
  runForSystem := fun _ run => run = .selected
  regimeValidForRun := fun _ run => run = .selected
  initialState := fun _ => .initial
  returnTime := fun _ => ()
  returnObservableNeighborhoodSelectedForRun := fun run _ => run = .selected
  numericalProtocol := fun _ => False
  validationChecksPass := fun _ => False
  reliableForReturnObservable := fun _ _ => False

def vacuousCalculationsWithoutProtocolModel :=
  vacuousCalculationsWithoutProtocol.selectedModel

theorem implication_valued_calculations_without_protocol_are_not_applicable :
    vacuousCalculationsWithoutProtocolModel.NumericalNearReturnSetup ∧
      vacuousCalculationsWithoutProtocolModel.ValidationCalculation ∧
      vacuousCalculationsWithoutProtocolModel.ValidationInterpretationBridge ∧
      vacuousCalculationsWithoutProtocolModel.NearReturnCalculation ∧
      ¬vacuousCalculationsWithoutProtocolModel.numericalProtocol .selected ∧
      ¬(vacuousCalculationsWithoutProtocol
        |>.NearReturnRouteApplicableAt
          vacuousCalculationsWithoutProtocolModel) ∧
      ¬(vacuousCalculationsWithoutProtocol
        |>.EstablishedValidatedNumericalNearReturnAt
          vacuousCalculationsWithoutProtocolModel) := by
  refine
    ⟨⟨rfl, rfl, rfl, rfl, rfl, trivial⟩, ?_, ?_, ?_, id, ?_, ?_⟩
  · intro protocol
    exact False.elim protocol
  · intro protocol
    exact False.elim protocol
  · intro reliable
    exact False.elim reliable
  · intro applicable
    exact applicable.2.2.1
  · intro established
    exact established.2.2.1

theorem implication_valued_calculations_without_protocol_are_not_directly_nonvacuous :
    vacuousCalculationsWithoutProtocolModel.NumericalNearReturnSetup ∧
      vacuousCalculationsWithoutProtocolModel.ValidationCalculation ∧
      vacuousCalculationsWithoutProtocolModel.ValidationInterpretationBridge ∧
      vacuousCalculationsWithoutProtocolModel.NearReturnCalculation ∧
      ¬(vacuousCalculationsWithoutProtocolModel
        |>.NonvacuousValidatedNumericalNearReturnAt) := by
  refine
    ⟨implication_valued_calculations_without_protocol_are_not_applicable.1,
      implication_valued_calculations_without_protocol_are_not_applicable.2.1,
      implication_valued_calculations_without_protocol_are_not_applicable.2.2.1,
      implication_valued_calculations_without_protocol_are_not_applicable.2.2.2.1,
      ?_⟩
  intro direct
  exact direct.2.1

def reliableEvolutionWithoutReturn :
    ValidatedNumericalNearReturnContext
      Unit TestRun TestState Unit where
  selectedSystem := ()
  selectedRun := .selected
  selectedFinalState := .far
  selectedReturnObservableNeighborhood := fun initialPoint finalPoint =>
    initialPoint = .initial ∧ finalPoint = .near
  evolution := fun _ =>
    { evolves := fun _ initialPoint finalPoint =>
        initialPoint = .initial ∧ finalPoint = .far
      positiveTime := fun _ => True }
  runForSystem := fun _ run => run = .selected
  regimeValidForRun := fun _ run => run = .selected
  initialState := fun _ => .initial
  returnTime := fun _ => ()
  returnObservableNeighborhoodSelectedForRun := fun run _ => run = .selected
  numericalProtocol := fun _ => True
  validationChecksPass := fun _ => True
  reliableForReturnObservable := fun _ _ => True

def reliableEvolutionWithoutReturnModel :=
  reliableEvolutionWithoutReturn.selectedModel

theorem validated_evolution_does_not_supply_near_return :
    reliableEvolutionWithoutReturnModel.NumericalNearReturnSetup ∧
      reliableEvolutionWithoutReturnModel.numericalProtocol .selected ∧
      reliableEvolutionWithoutReturnModel.validationChecksPass .selected ∧
      (reliableEvolutionWithoutReturnModel
        |>.reliableForReturnObservable .selected
          reliableEvolutionWithoutReturnModel.returnObservableNeighborhood) ∧
      ¬(reliableEvolutionWithoutReturnModel.evolution ()
        |>.NearRecursAt
          (reliableEvolutionWithoutReturnModel
            |>.returnObservableNeighborhood)
          () .initial) := by
  refine
    ⟨⟨rfl, rfl, rfl, rfl, rfl, trivial⟩,
      trivial, trivial, trivial, ?_⟩
  intro recurrence
  rcases recurrence.2 with
    ⟨final, ⟨_, finalFar⟩, ⟨_, finalNear⟩⟩
  exact TestState.noConfusion (finalFar.symm.trans finalNear)

/-- The lower-level numerical prediction forgets positive return time. -/
def nonpositiveTimePrediction :
    ValidatedNumericalNearReturnContext
      Unit TestRun TestState Unit where
  selectedSystem := ()
  selectedRun := .selected
  selectedFinalState := .near
  selectedReturnObservableNeighborhood := fun initialPoint finalPoint =>
    initialPoint = .initial ∧ finalPoint = .near
  evolution := fun _ =>
    { evolves := fun _ initialPoint finalPoint =>
        initialPoint = .initial ∧ finalPoint = .near
      positiveTime := fun _ => False }
  runForSystem := fun _ run => run = .selected
  regimeValidForRun := fun _ run => run = .selected
  initialState := fun _ => .initial
  returnTime := fun _ => ()
  returnObservableNeighborhoodSelectedForRun := fun run _ => run = .selected
  numericalProtocol := fun _ => True
  validationChecksPass := fun _ => True
  reliableForReturnObservable := fun _ _ => True

def nonpositiveTimePredictionModel :=
  nonpositiveTimePrediction.selectedModel

/-- A complete numerical prediction at a nonpositive time cannot establish the
narrower positive-time near-return physics. -/
theorem validated_prediction_without_positive_time_does_not_establish_near_return :
    ((nonpositiveTimePrediction.validatedNumericalPredictionModelAt
      nonpositiveTimePredictionModel)
        |>.NonvacuousValidatedNumericalPredictionAt) ∧
      ¬nonpositiveTimePredictionModel.NonvacuousValidatedNumericalNearReturnAt := by
  constructor
  · simp [ValidatedNumericalCalculationModel.NonvacuousValidatedNumericalPredictionAt,
      nonpositiveTimePredictionModel, nonpositiveTimePrediction,
      validatedNumericalPredictionModelAt, toValidatedNumericalPredictionContext,
      ValidatedNumericalPredictionContext.calculationModelAt,
      selectedModel, calculationModelAt]
  · intro nearReturn
    exact nearReturn.1.2.2.2.2.2

def neighborhoodReturnWithoutExactRecurrence :
    ValidatedNumericalNearReturnContext
      Unit TestRun TestState Unit where
  selectedSystem := ()
  selectedRun := .selected
  selectedFinalState := .near
  selectedReturnObservableNeighborhood := fun initialPoint finalPoint =>
    initialPoint = .initial ∧ finalPoint = .near
  evolution := fun _ =>
    { evolves := fun _ initialPoint finalPoint =>
        initialPoint = .initial ∧ finalPoint = .near
      positiveTime := fun _ => True }
  runForSystem := fun _ run => run = .selected
  regimeValidForRun := fun _ run => run = .selected
  initialState := fun _ => .initial
  returnTime := fun _ => ()
  returnObservableNeighborhoodSelectedForRun := fun run _ => run = .selected
  numericalProtocol := fun _ => True
  validationChecksPass := fun _ => True
  reliableForReturnObservable := fun _ _ => True

def neighborhoodReturnModel :=
  neighborhoodReturnWithoutExactRecurrence.selectedModel

def establishedNeighborhoodReturn :
    neighborhoodReturnWithoutExactRecurrence
      |>.EstablishedValidatedNumericalNearReturnAt
        neighborhoodReturnModel := by
  apply
    neighborhoodReturnWithoutExactRecurrence
      |>.applicable_route_establishes_validated_numerical_near_return
  apply
    neighborhoodReturnWithoutExactRecurrence
      |>.setup_validation_and_return_calculation_make_route_applicable
  · rfl
  · exact ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
  · trivial
  · intro _protocol
    trivial
  · intro _protocol _checks
    trivial
  · intro _reliable
    exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-!
The complete route, established endpoint, ordinary explanation, and selected
near-return phenomenon do not determine whether a paper-local derivation
obtained.
-/
theorem
    completed_near_return_route_and_ordinary_explanation_without_source_derivation_have_no_source_structural_explanation :
    neighborhoodReturnWithoutExactRecurrence.NearReturnRouteApplicableAt
        neighborhoodReturnModel ∧
      neighborhoodReturnWithoutExactRecurrence.EstablishedValidatedNumericalNearReturnAt
          neighborhoodReturnModel ∧
        neighborhoodReturnWithoutExactRecurrence.DirectStructuralValidatedNumericalNearReturnExplanationAt
            neighborhoodReturnModel ∧
          neighborhoodReturnModel.SelectedObservableNeighborhoodNearReturnPhenomenonAt ∧
            ¬neighborhoodReturnWithoutExactRecurrence.DirectSourceStructuralValidatedNumericalNearReturnExplanationAt
              neighborhoodReturnModel () (fun _ : Unit => False) := by
  have applicable :=
    neighborhoodReturnWithoutExactRecurrence
      |>.established_near_return_exposes_complete_route
        establishedNeighborhoodReturn
  have ordinary :=
    neighborhoodReturnWithoutExactRecurrence
      |>.applicable_route_realizes_structural_validated_numerical_near_return_explanation
        applicable
  have phenomenon :=
    neighborhoodReturnWithoutExactRecurrence
      |>.structural_near_return_explanation_entails_selected_phenomenon
        ordinary
  refine
    ⟨applicable, establishedNeighborhoodReturn, ordinary, phenomenon, ?_⟩
  intro sourced
  exact
    neighborhoodReturnWithoutExactRecurrence
      |>.source_structural_near_return_explanation_exposes_derivation sourced

theorem observable_near_return_does_not_establish_exact_state_recurrence :
    (neighborhoodReturnModel.evolution ()
      |>.NearRecursAt
        neighborhoodReturnModel.returnObservableNeighborhood
        () .initial) ∧
      ¬(neighborhoodReturnModel.evolution ()
        |>.RecursAt () .initial) := by
  refine
    ⟨⟨trivial, ⟨.near, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩⟩, ?_⟩
  intro recurrence
  exact TestState.noConfusion recurrence.2.2

def selectedRunOnly :
    ValidatedNumericalNearReturnContext
      Unit TestRun TestState Unit :=
  neighborhoodReturnWithoutExactRecurrence

def untestedRunModel :=
  selectedRunOnly.calculationModelAt () .untested .near
    selectedRunOnly.selectedReturnObservableNeighborhood

theorem one_validated_run_does_not_transfer_to_an_untested_run :
    selectedRunOnly.EstablishedValidatedNumericalNearReturnAt
        neighborhoodReturnModel ∧
      ¬untestedRunModel.NumericalNearReturnSetup := by
  refine ⟨establishedNeighborhoodReturn, ?_⟩
  intro setup
  exact TestRun.noConfusion setup.2.2.1

theorem selected_run_is_not_valid_in_untested_run_regime :
    ¬selectedRunOnly.toValidatedNumericalPredictionContext.validity.validAt
      ((), .selected) .untested := by
  intro valid
  exact TestRun.noConfusion valid.1

def arbitraryFarFinalStateModel :=
  selectedRunOnly.calculationModelAt () .selected .far
    selectedRunOnly.selectedReturnObservableNeighborhood

theorem established_near_return_does_not_select_an_arbitrary_final_state :
    selectedRunOnly.EstablishedValidatedNumericalNearReturnAt
        neighborhoodReturnModel ∧
      ¬selectedRunOnly.SelectedNearReturnResultAt
        arbitraryFarFinalStateModel := by
  refine ⟨establishedNeighborhoodReturn, ?_⟩
  intro selectedResult
  exact TestState.noConfusion selectedResult.2.1.2

inductive TestTheory where
  | selected

inductive TestWorld where
  | selected

def theoryRejectsEstablishedNearReturn :
    ValidatedNumericalNearReturnInterpretation
      TestTheory TestWorld Unit TestRun TestState Unit where
  theoryUsesValidatedNearReturnModel := fun _ _ => True
  validatedNearReturnModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ claim =>
    claim ≠ .establishedValidatedNumericalNearReturn
  physicalClaim := fun _ _ _ => True

theorem completed_near_return_does_not_supply_theory_model_grounding :
    (neighborhoodReturnWithoutExactRecurrence
        |>.EstablishedValidatedNumericalNearReturnAt
          neighborhoodReturnModel) ∧
      (neighborhoodReturnWithoutExactRecurrence
        |>.SelectedNearReturnResultAt neighborhoodReturnModel) ∧
      ¬(neighborhoodReturnWithoutExactRecurrence
        |>.TheoryModelGroundingAt
          theoryRejectsEstablishedNearReturn
          .selected .selected neighborhoodReturnModel) := by
  have selectedResult :
      neighborhoodReturnWithoutExactRecurrence
        |>.SelectedNearReturnResultAt neighborhoodReturnModel :=
    ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  refine ⟨establishedNeighborhoodReturn, selectedResult, ?_⟩
  intro grounding
  have transferred :=
    grounding.1.2
      ValidatedNumericalNearReturnClaim.establishedValidatedNumericalNearReturn
      ⟨rfl, establishedNeighborhoodReturn⟩
  exact transferred.2 rfl

def allNearReturnClaimsDeclaredTrue :
    ValidatedNumericalNearReturnInterpretation
      TestTheory TestWorld Unit TestRun TestState Unit where
  theoryUsesValidatedNearReturnModel := fun _ _ => True
  validatedNearReturnModelRepresentsWorld := fun _ _ => True
  theoryClaim := fun _ _ _ => True
  physicalClaim := fun _ _ _ => True

def declaredGroundingWithoutNearReturnRoute :
    protocolAndChecksWithoutInterpretation.TheoryModelGroundingAt
      allNearReturnClaimsDeclaredTrue .selected .selected
        protocolAndChecksWithoutInterpretationModel := by
  apply
    protocolAndChecksWithoutInterpretation
      |>.theory_model_inputs_establish_grounding
        allNearReturnClaimsDeclaredTrue
  · exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩⟩
  · trivial
  · trivial
  · intro _claim _modelClaim
    trivial
  · intro _claim _modelClaim
    trivial

theorem selected_near_return_setup_can_ground_without_return_output :
    (protocolAndChecksWithoutInterpretation
      |>.SelectedValidatedNumericalNearReturnSetupAt
        protocolAndChecksWithoutInterpretationModel) ∧
      protocolAndChecksWithoutInterpretation.TheoryModelGroundingAt
        allNearReturnClaimsDeclaredTrue .selected .selected
          protocolAndChecksWithoutInterpretationModel ∧
        ¬(protocolAndChecksWithoutInterpretation
          |>.EstablishedValidatedNumericalNearReturnAt
            protocolAndChecksWithoutInterpretationModel) := by
  refine
    ⟨⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩⟩,
      declaredGroundingWithoutNearReturnRoute, ?_⟩
  intro established
  exact established.2.2.2.2.1

theorem theory_model_grounding_does_not_supply_near_return_route :
    protocolAndChecksWithoutInterpretation.TheoryModelGroundingAt
        allNearReturnClaimsDeclaredTrue .selected .selected
          protocolAndChecksWithoutInterpretationModel ∧
      ¬protocolAndChecksWithoutInterpretation.NearReturnRouteApplicableAt
        protocolAndChecksWithoutInterpretationModel :=
  ⟨declaredGroundingWithoutNearReturnRoute,
    protocol_and_checks_do_not_supply_reliability_interpretation.2.2.2.1⟩

theorem theory_and_world_near_return_claims_do_not_reconstruct_route :
    let calculation := vacuousCalculationsWithoutProtocolModel
    let semantic :=
      vacuousCalculationsWithoutProtocol.toTheoryModelContext
        allNearReturnClaimsDeclaredTrue
    semantic.theoryEntails
        (validatedNumericalNearReturnTheoryAt
          TestTheory.selected calculation)
        .establishedValidatedNumericalNearReturn () ∧
      semantic.trueIn
          (validatedNumericalNearReturnWorldAt
            TestWorld.selected calculation)
          .establishedValidatedNumericalNearReturn () ∧
        ¬(vacuousCalculationsWithoutProtocol
          |>.EstablishedValidatedNumericalNearReturnAt
            calculation) := by
  dsimp
  refine ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ?_⟩
  exact
    implication_valued_calculations_without_protocol_are_not_applicable
      |>.2.2.2.2.2.2

def numericalOutputsWithoutSelectedPhysicalSetup :
    ValidatedNumericalNearReturnContext
      Unit TestRun TestState Unit where
  selectedSystem := ()
  selectedRun := .selected
  selectedFinalState := .near
  selectedReturnObservableNeighborhood := fun initialPoint finalPoint =>
    initialPoint = .initial ∧ finalPoint = .near
  evolution := fun _ =>
    { evolves := fun _ initialPoint finalPoint =>
        initialPoint = .initial ∧ finalPoint = .near
      positiveTime := fun _ => True }
  runForSystem := fun _ _ => False
  regimeValidForRun := fun _ _ => True
  initialState := fun _ => .initial
  returnTime := fun _ => ()
  returnObservableNeighborhoodSelectedForRun := fun _ _ => True
  numericalProtocol := fun _ => True
  validationChecksPass := fun _ => True
  reliableForReturnObservable := fun _ _ => True

def numericalOutputsWithoutSelectedPhysicalSetupModel :=
  numericalOutputsWithoutSelectedPhysicalSetup.selectedModel

theorem numerical_outputs_without_selected_physical_setup_cannot_ground :
    (numericalOutputsWithoutSelectedPhysicalSetup
      |>.SelectedValidatedNumericalNearReturnSemanticsAt
        numericalOutputsWithoutSelectedPhysicalSetupModel) ∧
      numericalOutputsWithoutSelectedPhysicalSetupModel.numericalProtocol
          .selected ∧
        numericalOutputsWithoutSelectedPhysicalSetupModel.validationChecksPass
            .selected ∧
          numericalOutputsWithoutSelectedPhysicalSetupModel.reliableForReturnObservable
              .selected
              numericalOutputsWithoutSelectedPhysicalSetupModel.returnObservableNeighborhood ∧
            (numericalOutputsWithoutSelectedPhysicalSetup
              |>.SelectedNearReturnResultAt
                numericalOutputsWithoutSelectedPhysicalSetupModel) ∧
              ¬(numericalOutputsWithoutSelectedPhysicalSetup
                |>.SelectedValidatedNumericalNearReturnSetupAt
                  numericalOutputsWithoutSelectedPhysicalSetupModel) ∧
                ¬(numericalOutputsWithoutSelectedPhysicalSetup
                  |>.EstablishedValidatedNumericalNearReturnAt
                    numericalOutputsWithoutSelectedPhysicalSetupModel) ∧
                  ¬(numericalOutputsWithoutSelectedPhysicalSetup
                    |>.TheoryModelGroundingAt
                      allNearReturnClaimsDeclaredTrue .selected .selected
                        numericalOutputsWithoutSelectedPhysicalSetupModel) := by
  refine
    ⟨rfl, trivial, trivial, trivial,
      ⟨rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩, ?_, ?_, ?_⟩
  · intro selectedSetup
    exact selectedSetup.2.2.2.1
  · intro established
    exact established.2.1.2.2.1
  · intro grounding
    exact
      (numericalOutputsWithoutSelectedPhysicalSetup
        |>.theory_model_grounding_exposes_selected_near_return_setup
          grounding).2.2.2.1

def selectedSemanticsContext :
    ValidatedNumericalNearReturnContext Bool Bool Bool Bool where
  selectedSystem := false
  selectedRun := false
  selectedFinalState := false
  selectedReturnObservableNeighborhood :=
    fun initialState finalState =>
      initialState = false ∧ finalState = false
  evolution := fun system =>
    { evolves := fun time initialState finalState =>
        system = false ∧ time = false ∧
          initialState = false ∧ finalState = false
      positiveTime := fun time => time = false }
  runForSystem := fun system run => system = false ∧ run = false
  regimeValidForRun := fun system run => system = false ∧ run = false
  initialState := fun run => run
  returnTime := fun run => run
  returnObservableNeighborhoodSelectedForRun := fun run observable =>
    run = false ∧ observable false false
  numericalProtocol := fun run => run = false
  validationChecksPass := fun run => run = false
  reliableForReturnObservable := fun run observable =>
    run = false ∧ observable false false

def selectedSemanticsModel :=
  selectedSemanticsContext.selectedModel

def changedSystemModel :
    ValidatedNumericalNearReturnCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with system := true }

def changedRunModel :
    ValidatedNumericalNearReturnCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with run := true }

def changedInitialStateModel :
    ValidatedNumericalNearReturnCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with initialState := true }

def changedReturnTimeModel :
    ValidatedNumericalNearReturnCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with returnTime := true }

def changedFinalStateModel :
    ValidatedNumericalNearReturnCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with finalState := true }

def changedReturnObservableNeighborhoodModel :
    ValidatedNumericalNearReturnCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      returnObservableNeighborhood := fun _ _ => True }

def changedEvolutionModel :
    ValidatedNumericalNearReturnCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      evolution := fun _ =>
        { evolves := fun _ _ _ => True
          positiveTime := fun _ => True } }

def changedRunForSystemModel :
    ValidatedNumericalNearReturnCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with runForSystem := fun _ _ => True }

def changedRegimeValidityModel :
    ValidatedNumericalNearReturnCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with regimeValidForRun := fun _ _ => True }

def changedInitialStateSelectorModel :
    ValidatedNumericalNearReturnCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with initialStateForRun := fun _ => true }

def changedReturnTimeSelectorModel :
    ValidatedNumericalNearReturnCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with returnTimeForRun := fun _ => true }

def changedReturnObservableSelectionModel :
    ValidatedNumericalNearReturnCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      returnObservableNeighborhoodSelectedForRun := fun _ _ => True }

def changedProtocolModel :
    ValidatedNumericalNearReturnCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with numericalProtocol := fun _ => True }

def changedValidationModel :
    ValidatedNumericalNearReturnCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with validationChecksPass := fun _ => True }

def changedReliabilityModel :
    ValidatedNumericalNearReturnCalculationModel Bool Bool Bool Bool :=
  { selectedSemanticsModel with
      reliableForReturnObservable := fun _ _ => True }

theorem selected_near_return_indices_are_distinct :
    (selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          selectedSemanticsModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedSystemModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedRunModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedInitialStateModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedReturnTimeModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedFinalStateModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedReturnObservableNeighborhoodModel) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro equal
    have changed := congrArg (fun model => model.system) equal
    simp [changedSystemModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, calculationModelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.run) equal
    simp [changedRunModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, calculationModelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.initialState) equal
    simp [changedInitialStateModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, calculationModelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.returnTime) equal
    simp [changedReturnTimeModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, calculationModelAt] at changed
  · intro equal
    have changed := congrArg (fun model => model.finalState) equal
    simp [changedFinalStateModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, calculationModelAt] at changed
  · intro equal
    have changed :=
      congrArg (fun model => model.returnObservableNeighborhood true true) equal
    simp [changedReturnObservableNeighborhoodModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, calculationModelAt] at changed

theorem selected_near_return_relations_are_not_semantically_inert :
    (¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedEvolutionModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedRunForSystemModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedRegimeValidityModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedInitialStateSelectorModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedReturnTimeSelectorModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedReturnObservableSelectionModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedProtocolModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedValidationModel)) ∧
      ¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedReliabilityModel) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro selected
    have changed :=
      congrArg
        (fun model => (model.evolution false).positiveTime true)
        selected
    simp [changedEvolutionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, calculationModelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.runForSystem true true) selected
    simp [changedRunForSystemModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, calculationModelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.regimeValidForRun true true) selected
    simp [changedRegimeValidityModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, calculationModelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.initialStateForRun false) selected
    simp [changedInitialStateSelectorModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, calculationModelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.returnTimeForRun false) selected
    simp [changedReturnTimeSelectorModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, calculationModelAt] at changed
  · intro selected
    have changed :=
      congrArg
        (fun model =>
          model.returnObservableNeighborhoodSelectedForRun
            true (fun _ _ => True))
        selected
    simp [changedReturnObservableSelectionModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, calculationModelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.numericalProtocol true) selected
    simp [changedProtocolModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, calculationModelAt] at changed
  · intro selected
    have changed :=
      congrArg (fun model => model.validationChecksPass true) selected
    simp [changedValidationModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, calculationModelAt] at changed
  · intro selected
    have changedAtTrue :=
      congrArg
        (fun model =>
          model.reliableForReturnObservable true (fun _ _ => True))
        selected
    simp [changedReliabilityModel, selectedSemanticsModel,
      selectedSemanticsContext, selectedModel, calculationModelAt]
      at changedAtTrue

theorem selected_near_return_indices_and_relations_are_not_semantically_inert :
    ((selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          selectedSemanticsModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedSystemModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedRunModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedInitialStateModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedReturnTimeModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedFinalStateModel) ∧
      ¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedReturnObservableNeighborhoodModel)) ∧
    ((¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedEvolutionModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedRunForSystemModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedRegimeValidityModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedInitialStateSelectorModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedReturnTimeSelectorModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedReturnObservableSelectionModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedProtocolModel)) ∧
      (¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedValidationModel)) ∧
      ¬(selectedSemanticsContext
        |>.SelectedValidatedNumericalNearReturnSemanticsAt
          changedReliabilityModel)) :=
  ⟨selected_near_return_indices_are_distinct,
    selected_near_return_relations_are_not_semantically_inert⟩

inductive DirectValidatedNearReturnIndex where
  | system
  | run
  | initialState
  | returnTime
  | finalState
  | returnObservableNeighborhood
deriving DecidableEq, Repr

inductive DirectValidatedNearReturnRelation where
  | evolution
  | runForSystem
  | regimeValidity
  | initialStateSelector
  | returnTimeSelector
  | returnObservableSelection
  | numericalProtocol
  | validationChecks
  | reliability
deriving DecidableEq, Repr

def modelWithChangedDirectValidatedNearReturnIndex
    (index : DirectValidatedNearReturnIndex) :
    ValidatedNumericalNearReturnCalculationModel Bool Bool Bool Bool :=
  match index with
  | .system => changedSystemModel
  | .run => changedRunModel
  | .initialState => changedInitialStateModel
  | .returnTime => changedReturnTimeModel
  | .finalState => changedFinalStateModel
  | .returnObservableNeighborhood =>
      {
        selectedSemanticsModel with
        returnObservableNeighborhood := fun _ _ => False
      }

def modelWithChangedDirectValidatedNearReturnRelation
    (relation : DirectValidatedNearReturnRelation) :
    ValidatedNumericalNearReturnCalculationModel Bool Bool Bool Bool :=
  match relation with
  | .evolution =>
      {
        selectedSemanticsModel with
        evolution := fun _ =>
          { evolves := fun _ _ _ => False
            positiveTime := fun _ => False }
      }
  | .runForSystem =>
      { selectedSemanticsModel with runForSystem := fun _ _ => False }
  | .regimeValidity =>
      { selectedSemanticsModel with regimeValidForRun := fun _ _ => False }
  | .initialStateSelector =>
      { selectedSemanticsModel with initialStateForRun := fun _ => true }
  | .returnTimeSelector =>
      { selectedSemanticsModel with returnTimeForRun := fun _ => true }
  | .returnObservableSelection =>
      {
        selectedSemanticsModel with
        returnObservableNeighborhoodSelectedForRun := fun _ _ => False
      }
  | .numericalProtocol =>
      { selectedSemanticsModel with numericalProtocol := fun _ => False }
  | .validationChecks =>
      { selectedSemanticsModel with validationChecksPass := fun _ => False }
  | .reliability =>
      {
        selectedSemanticsModel with
        reliableForReturnObservable := fun _ _ => False
      }

theorem selected_near_return_model_exhibits_nonvacuous_validated_numerical_near_return :
    selectedSemanticsModel.NonvacuousValidatedNumericalNearReturnAt := by
  simp [
    ValidatedNumericalNearReturnCalculationModel.NonvacuousValidatedNumericalNearReturnAt,
    ValidatedNumericalNearReturnCalculationModel.NumericalNearReturnSetup,
    selectedSemanticsModel, selectedSemanticsContext, selectedModel,
    calculationModelAt]

theorem every_selected_near_return_index_directly_changes_nonvacuous_near_return :
    ∀ index : DirectValidatedNearReturnIndex,
      selectedSemanticsModel.NonvacuousValidatedNumericalNearReturnAt ∧
        ¬(modelWithChangedDirectValidatedNearReturnIndex index
          |>.NonvacuousValidatedNumericalNearReturnAt) := by
  intro index
  constructor
  · exact
      selected_near_return_model_exhibits_nonvacuous_validated_numerical_near_return
  · cases index <;>
      simp [
        ValidatedNumericalNearReturnCalculationModel.NonvacuousValidatedNumericalNearReturnAt,
        ValidatedNumericalNearReturnCalculationModel.NumericalNearReturnSetup,
        modelWithChangedDirectValidatedNearReturnIndex, changedSystemModel,
        changedRunModel, changedInitialStateModel, changedReturnTimeModel,
        changedFinalStateModel, selectedSemanticsModel,
        selectedSemanticsContext, selectedModel, calculationModelAt]

theorem every_near_return_relation_directly_changes_nonvacuous_near_return :
    ∀ relation : DirectValidatedNearReturnRelation,
      selectedSemanticsModel.NonvacuousValidatedNumericalNearReturnAt ∧
        ¬(modelWithChangedDirectValidatedNearReturnRelation relation
          |>.NonvacuousValidatedNumericalNearReturnAt) := by
  intro relation
  constructor
  · exact
      selected_near_return_model_exhibits_nonvacuous_validated_numerical_near_return
  · cases relation <;>
      simp [
        ValidatedNumericalNearReturnCalculationModel.NonvacuousValidatedNumericalNearReturnAt,
        ValidatedNumericalNearReturnCalculationModel.NumericalNearReturnSetup,
        modelWithChangedDirectValidatedNearReturnRelation,
        selectedSemanticsModel, selectedSemanticsContext, selectedModel,
        calculationModelAt]

theorem all_fifteen_near_return_model_components_directly_change_nonvacuous_near_return :
    selectedSemanticsModel.NonvacuousValidatedNumericalNearReturnAt ∧
      (∀ index : DirectValidatedNearReturnIndex,
        ¬(modelWithChangedDirectValidatedNearReturnIndex index
          |>.NonvacuousValidatedNumericalNearReturnAt)) ∧
        ∀ relation : DirectValidatedNearReturnRelation,
          ¬(modelWithChangedDirectValidatedNearReturnRelation relation
            |>.NonvacuousValidatedNumericalNearReturnAt) := by
  constructor
  · exact
      selected_near_return_model_exhibits_nonvacuous_validated_numerical_near_return
  constructor
  · intro index
    exact
      (every_selected_near_return_index_directly_changes_nonvacuous_near_return
        index).2
  · intro relation
    exact
      (every_near_return_relation_directly_changes_nonvacuous_near_return
        relation).2

inductive PhysicalNumericalNearReturnSource where
  | fermiPastaUlam1955FixedEndpointChain
  | zabuskyKruskal1965PeriodicKdVSolitons
deriving DecidableEq, Repr

inductive PhysicalNumericalNearReturnSystem where
  | weaklyNonlinearDiscreteChain
  | periodicNonlinearDispersiveContinuum
deriving DecidableEq, Repr

inductive PhysicalNumericalReturnObservable where
  | firstFourierModeEnergy
  | periodicWaveformProfile
  | exactFullPhaseSpaceState
deriving DecidableEq, Repr

inductive PhysicalNumericalValidationMethod where
  | totalEnergyAndOnePercentLinearControl
  | exactMomentumAndFiveFigureEnergyControl
deriving DecidableEq, Repr

inductive PhysicalNumericalNearReturnSourceBridge where
  | fpuFixedEndpointQuadraticNearestNeighborEquation
  | fpuWeakNonlinearForceIsOneTenthOfLinearForce
  | fpuFiniteDifferenceEvolvesParticleCoordinates
  | fpuFourierAnalysisSelectsFirstModeEnergy
  | fpuTotalEnergyAndLinearControlAreSeparate
  | fpuThirtyThousandCycleOnePercentModalReturn
  | fpuOnlyFewLowModesExchangeEnergy
  | fpuThreeSelectedForceLawsDoNotProveUniversality
  | fpuLaterEquipartitionAndQuasiStateRemainOpen
  | zkPeriodicKdVRetainsNonlinearityAndDispersion
  | zkCosineInitialProfileHasPeriodTwo
  | zkDispersionParameterIsZeroPointZeroTwoTwo
  | zkIsolatedPulseRetainsWidthAndSpeedFormulas
  | zkEightSolitonsPreserveIdentityOutsideOverlap
  | zkCloseInteractionMechanismRemainsUnresolved
  | zkMomentumConservationIsExactButEnergyIsApproximate
  | zkFirstProfileRecursNearThirtyPointFourBreakdownTimes
  | zkSecondProfileRecurrenceIsWorseThanFirst
  | zkFiniteRecurrenceDoesNotExcludeLaterThermalization
deriving DecidableEq, Repr

inductive PhysicalNumericalNearReturnInterpretiveClaim where
  | selectedObservableNearReturnIsEstablished
  | modalEnergyReturnImpliesExactFullStateRecurrence
  | finiteChainEvidenceProvesUniversalNonergodicity
  | quasiStateConjectureIsAlreadyEstablished
  | isolatedPulseFormulaResolvesCloseCollision
  | exactMomentumConservationImpliesExactNumericalEnergy
  | waveformNearReturnImpliesExactStateRecurrence
  | finiteKdVRunExcludesEventualThermalization
deriving DecidableEq, Repr

structure PhysicalNumericalNearReturnReadout where
  source : PhysicalNumericalNearReturnSource
  system : PhysicalNumericalNearReturnSystem
  observable : PhysicalNumericalReturnObservable
  validation : PhysicalNumericalValidationMethod
  particleCount : Nat
  initialMode : Nat
  computationalCycleCount : Nat
  quadraticForceCoefficient : Real
  integrationTimeStepSquared : Real
  linearForceValue : Real
  nonlinearForceValue : Real
  accelerationValue : Real
  leftEndpointDisplacement : Real
  rightEndpointDisplacement : Real
  particleCoordinatesEvolved : Bool
  fourierModalEnergyCalculated : Bool
  firstModeInitialEnergy : Real
  firstModeReturnEnergy : Real
  firstModeRelativeTolerance : Real
  linearControlRelativeError : Real
  totalEnergyDrift : Real
  selectedRunCount : Nat
  selectedNonEquipartitionCount : Nat
  comparisonRunCount : Nat
  comparisonNonEquipartitionCount : Nat
  reportedEquipartitionDeficit : Real
  laterEquipartitionDeficit : Real
  fieldValue : Real
  timeDerivativeValue : Real
  spatialDerivativeValue : Real
  thirdSpatialDerivativeValue : Real
  dispersionParameter : Real
  spatialPeriod : Real
  initialProfileAtOrigin : Real
  initialProfileAtHalfPeriod : Real
  pulseBackground : Real
  pulsePeak : Real
  pulseContrast : Real
  pulseWidth : Real
  pulseSpeed : Real
  pulseCount : Nat
  widthComparisonResidual : Real
  widthComparisonTolerance : Real
  speedComparisonResidual : Real
  speedComparisonTolerance : Real
  closeInteractionResolved : Bool
  momentumDrift : Real
  numericalEnergyDrift : Real
  numericalEnergyTolerance : Real
  recurrenceTime : Real
  firstProfileResidual : Real
  secondProfileResidual : Real
  profileReturnTolerance : Real
  fullStateResidual : Real
  exactStateRecurrenceEstablished : Bool
  universalNonergodicityEstablished : Bool
  eventualThermalizationExcluded : Bool
  quasiStateConjectureEstablished : Bool

noncomputable def physicalFPU1955FixedEndpointReadout :
    PhysicalNumericalNearReturnReadout where
  source := .fermiPastaUlam1955FixedEndpointChain
  system := .weaklyNonlinearDiscreteChain
  observable := .firstFourierModeEnergy
  validation := .totalEnergyAndOnePercentLinearControl
  particleCount := 32
  initialMode := 1
  computationalCycleCount := 30000
  quadraticForceCoefficient := 1 / 4
  integrationTimeStepSquared := 1 / 8
  linearForceValue := 10
  nonlinearForceValue := 1
  accelerationValue := 11
  leftEndpointDisplacement := 0
  rightEndpointDisplacement := 0
  particleCoordinatesEvolved := true
  fourierModalEnergyCalculated := true
  firstModeInitialEnergy := 100
  firstModeReturnEnergy := 99
  firstModeRelativeTolerance := 1 / 100
  linearControlRelativeError := 1 / 100
  totalEnergyDrift := 0
  selectedRunCount := 3
  selectedNonEquipartitionCount := 3
  comparisonRunCount := 4
  comparisonNonEquipartitionCount := 3
  reportedEquipartitionDeficit := 1
  laterEquipartitionDeficit := 0
  fieldValue := 0
  timeDerivativeValue := 0
  spatialDerivativeValue := 0
  thirdSpatialDerivativeValue := 0
  dispersionParameter := 0
  spatialPeriod := 0
  initialProfileAtOrigin := 0
  initialProfileAtHalfPeriod := 0
  pulseBackground := 0
  pulsePeak := 0
  pulseContrast := 0
  pulseWidth := 0
  pulseSpeed := 0
  pulseCount := 0
  widthComparisonResidual := 0
  widthComparisonTolerance := 0
  speedComparisonResidual := 0
  speedComparisonTolerance := 0
  closeInteractionResolved := false
  momentumDrift := 0
  numericalEnergyDrift := 0
  numericalEnergyTolerance := 0
  recurrenceTime := 30000
  firstProfileResidual := 0
  secondProfileResidual := 0
  profileReturnTolerance := 0
  fullStateResidual := 1
  exactStateRecurrenceEstablished := false
  universalNonergodicityEstablished := false
  eventualThermalizationExcluded := false
  quasiStateConjectureEstablished := false

noncomputable def physicalZK1965PeriodicKdVReadout :
    PhysicalNumericalNearReturnReadout where
  source := .zabuskyKruskal1965PeriodicKdVSolitons
  system := .periodicNonlinearDispersiveContinuum
  observable := .periodicWaveformProfile
  validation := .exactMomentumAndFiveFigureEnergyControl
  particleCount := 0
  initialMode := 0
  computationalCycleCount := 0
  quadraticForceCoefficient := 0
  integrationTimeStepSquared := 0
  linearForceValue := 0
  nonlinearForceValue := 0
  accelerationValue := 0
  leftEndpointDisplacement := 0
  rightEndpointDisplacement := 0
  particleCoordinatesEvolved := false
  fourierModalEnergyCalculated := false
  firstModeInitialEnergy := 0
  firstModeReturnEnergy := 0
  firstModeRelativeTolerance := 0
  linearControlRelativeError := 0
  totalEnergyDrift := 0
  selectedRunCount := 0
  selectedNonEquipartitionCount := 0
  comparisonRunCount := 0
  comparisonNonEquipartitionCount := 0
  reportedEquipartitionDeficit := 0
  laterEquipartitionDeficit := 0
  fieldValue := 2
  timeDerivativeValue := -(500121 / 250000)
  spatialDerivativeValue := 1
  thirdSpatialDerivativeValue := 1
  dispersionParameter := 11 / 500
  spatialPeriod := 2
  initialProfileAtOrigin := 1
  initialProfileAtHalfPeriod := -1
  pulseBackground := 0
  pulsePeak := 3
  pulseContrast := 3
  pulseWidth := 11 / 250
  pulseSpeed := 1
  pulseCount := 8
  widthComparisonResidual := 1 / 100
  widthComparisonTolerance := 1 / 100
  speedComparisonResidual := 1 / 5
  speedComparisonTolerance := 1 / 5
  closeInteractionResolved := false
  momentumDrift := 0
  numericalEnergyDrift := 1 / 100000
  numericalEnergyTolerance := 1 / 100000
  recurrenceTime := 304 / 10
  firstProfileResidual := 1 / 100
  secondProfileResidual := 2 / 100
  profileReturnTolerance := 1 / 100
  fullStateResidual := 1
  exactStateRecurrenceEstablished := false
  universalNonergodicityEstablished := false
  eventualThermalizationExcluded := false
  quasiStateConjectureEstablished := false

def PhysicalFiniteNumericalNearReturnAt
    (readout : PhysicalNumericalNearReturnReadout) : Prop :=
  0 < readout.recurrenceTime ∧
    readout.exactStateRecurrenceEstablished = false ∧
      readout.fullStateResidual ≠ 0 ∧
        selectedSemanticsModel.NonvacuousValidatedNumericalNearReturnAt

def PhysicalFPUFixedEndpointQuadraticDynamicsAt
    (readout : PhysicalNumericalNearReturnReadout) : Prop :=
  readout.source = .fermiPastaUlam1955FixedEndpointChain ∧
    readout.system = .weaklyNonlinearDiscreteChain ∧
      readout.observable = .firstFourierModeEnergy ∧
        readout.validation = .totalEnergyAndOnePercentLinearControl ∧
          PhysicalFiniteNumericalNearReturnAt readout ∧
            readout.particleCount = 32 ∧
              readout.initialMode = 1 ∧
                readout.computationalCycleCount = 30000 ∧
                  readout.quadraticForceCoefficient = 1 / 4 ∧
                    readout.integrationTimeStepSquared = 1 / 8 ∧
                      0 < readout.linearForceValue ∧
                        0 < readout.nonlinearForceValue ∧
                          10 * readout.nonlinearForceValue =
                              readout.linearForceValue ∧
                            readout.accelerationValue =
                                readout.linearForceValue +
                                  readout.nonlinearForceValue ∧
                              readout.leftEndpointDisplacement = 0 ∧
                                readout.rightEndpointDisplacement = 0 ∧
                                  readout.particleCoordinatesEvolved = true ∧
                                    readout.fourierModalEnergyCalculated = true

def PhysicalFPUValidatedModalNearReturnAt
    (readout : PhysicalNumericalNearReturnReadout) : Prop :=
  PhysicalFPUFixedEndpointQuadraticDynamicsAt readout ∧
    |readout.totalEnergyDrift| ≤ 1 / 100 ∧
      |readout.linearControlRelativeError| ≤ 1 / 100 ∧
        0 < readout.firstModeInitialEnergy ∧
          readout.firstModeRelativeTolerance = 1 / 100 ∧
            |readout.firstModeReturnEnergy -
                readout.firstModeInitialEnergy| ≤
              readout.firstModeRelativeTolerance *
                readout.firstModeInitialEnergy

def PhysicalFPUFiniteThermalizationScopeAt
    (readout : PhysicalNumericalNearReturnReadout) : Prop :=
  0 < readout.reportedEquipartitionDeficit ∧
    readout.laterEquipartitionDeficit = 0 ∧
      readout.selectedRunCount = 3 ∧
        readout.selectedNonEquipartitionCount = readout.selectedRunCount ∧
          readout.comparisonRunCount = 4 ∧
            readout.comparisonNonEquipartitionCount <
              readout.comparisonRunCount ∧
                readout.universalNonergodicityEstablished = false ∧
                  readout.eventualThermalizationExcluded = false ∧
                    readout.quasiStateConjectureEstablished = false

def PhysicalKdVNonlinearDispersiveEquationAt
    (readout : PhysicalNumericalNearReturnReadout) : Prop :=
  readout.source = .zabuskyKruskal1965PeriodicKdVSolitons ∧
    readout.system = .periodicNonlinearDispersiveContinuum ∧
      readout.observable = .periodicWaveformProfile ∧
        readout.validation = .exactMomentumAndFiveFigureEnergyControl ∧
          PhysicalFiniteNumericalNearReturnAt readout ∧
            readout.dispersionParameter = 11 / 500 ∧
              0 < readout.dispersionParameter ∧
                readout.fieldValue * readout.spatialDerivativeValue ≠ 0 ∧
                  readout.thirdSpatialDerivativeValue ≠ 0 ∧
                    readout.timeDerivativeValue +
                        readout.fieldValue * readout.spatialDerivativeValue +
                          readout.dispersionParameter ^ 2 *
                            readout.thirdSpatialDerivativeValue = 0 ∧
                      readout.spatialPeriod = 2 ∧
                        readout.initialProfileAtOrigin = 1 ∧
                          readout.initialProfileAtHalfPeriod = -1

def PhysicalKdVIsolatedPulseFormulaAt
    (readout : PhysicalNumericalNearReturnReadout) : Prop :=
  PhysicalKdVNonlinearDispersiveEquationAt readout ∧
    0 < readout.pulseContrast ∧
      readout.pulseContrast = readout.pulsePeak - readout.pulseBackground ∧
        readout.pulseWidth ^ 2 * readout.pulseContrast =
            12 * readout.dispersionParameter ^ 2 ∧
          readout.pulseSpeed =
            readout.pulseBackground + readout.pulseContrast / 3

def PhysicalKdVValidatedSolitonTrainAt
    (readout : PhysicalNumericalNearReturnReadout) : Prop :=
  PhysicalKdVIsolatedPulseFormulaAt readout ∧
    readout.pulseCount = 8 ∧
      0 < readout.widthComparisonTolerance ∧
        |readout.widthComparisonResidual| ≤
          readout.widthComparisonTolerance ∧
          0 < readout.speedComparisonTolerance ∧
            |readout.speedComparisonResidual| ≤
              readout.speedComparisonTolerance ∧
                readout.closeInteractionResolved = false ∧
                  readout.momentumDrift = 0 ∧
                    readout.numericalEnergyTolerance = 1 / 100000 ∧
                      0 < readout.numericalEnergyDrift ∧
                        |readout.numericalEnergyDrift| ≤
                          readout.numericalEnergyTolerance

def PhysicalKdVWaveformNearRecurrenceAt
    (readout : PhysicalNumericalNearReturnReadout) : Prop :=
  PhysicalKdVValidatedSolitonTrainAt readout ∧
    readout.recurrenceTime = 304 / 10 ∧
      0 < readout.profileReturnTolerance ∧
        |readout.firstProfileResidual| ≤
            readout.profileReturnTolerance ∧
          readout.firstProfileResidual < readout.secondProfileResidual ∧
            readout.exactStateRecurrenceEstablished = false ∧
              readout.eventualThermalizationExcluded = false

def PhysicalNumericalNearReturnSourceScopeAt
    (readout : PhysicalNumericalNearReturnReadout) : Prop :=
  match readout.source with
  | .fermiPastaUlam1955FixedEndpointChain =>
      PhysicalFPUFiniteThermalizationScopeAt readout
  | .zabuskyKruskal1965PeriodicKdVSolitons =>
      readout.closeInteractionResolved = false ∧
        readout.exactStateRecurrenceEstablished = false ∧
          readout.eventualThermalizationExcluded = false

def PhysicalSourceNumericalNearReturnAt
    (source : PhysicalNumericalNearReturnSource)
    (readout : PhysicalNumericalNearReturnReadout) : Prop :=
  readout.source = source ∧
    PhysicalFiniteNumericalNearReturnAt readout ∧
      PhysicalNumericalNearReturnSourceScopeAt readout ∧
        ((source = .fermiPastaUlam1955FixedEndpointChain ∧
            PhysicalFPUValidatedModalNearReturnAt readout) ∨
          (source = .zabuskyKruskal1965PeriodicKdVSolitons ∧
            PhysicalKdVWaveformNearRecurrenceAt readout))

def physicalNumericalNearReturnSourceBridges :
    PhysicalNumericalNearReturnSource →
      List PhysicalNumericalNearReturnSourceBridge
  | .fermiPastaUlam1955FixedEndpointChain =>
      [.fpuFixedEndpointQuadraticNearestNeighborEquation,
        .fpuWeakNonlinearForceIsOneTenthOfLinearForce,
        .fpuFiniteDifferenceEvolvesParticleCoordinates,
        .fpuFourierAnalysisSelectsFirstModeEnergy,
        .fpuTotalEnergyAndLinearControlAreSeparate,
        .fpuThirtyThousandCycleOnePercentModalReturn,
        .fpuOnlyFewLowModesExchangeEnergy,
        .fpuThreeSelectedForceLawsDoNotProveUniversality,
        .fpuLaterEquipartitionAndQuasiStateRemainOpen]
  | .zabuskyKruskal1965PeriodicKdVSolitons =>
      [.zkPeriodicKdVRetainsNonlinearityAndDispersion,
        .zkCosineInitialProfileHasPeriodTwo,
        .zkDispersionParameterIsZeroPointZeroTwoTwo,
        .zkIsolatedPulseRetainsWidthAndSpeedFormulas,
        .zkEightSolitonsPreserveIdentityOutsideOverlap,
        .zkCloseInteractionMechanismRemainsUnresolved,
        .zkMomentumConservationIsExactButEnergyIsApproximate,
        .zkFirstProfileRecursNearThirtyPointFourBreakdownTimes,
        .zkSecondProfileRecurrenceIsWorseThanFirst,
        .zkFiniteRecurrenceDoesNotExcludeLaterThermalization]

def physicalNumericalNearReturnSourceBridgeAt
    (source : PhysicalNumericalNearReturnSource)
    (bridge : PhysicalNumericalNearReturnSourceBridge) : Prop :=
  bridge ∈ physicalNumericalNearReturnSourceBridges source

def physicalNumericalNearReturnInterpretationPossibility :
    PossibilityStatusContext
      PhysicalNumericalNearReturnInterpretiveClaim
        PhysicalNumericalNearReturnSource where
  consideredPossibleAt
    | .modalEnergyReturnImpliesExactFullStateRecurrence,
        .fermiPastaUlam1955FixedEndpointChain => True
    | .finiteChainEvidenceProvesUniversalNonergodicity,
        .fermiPastaUlam1955FixedEndpointChain => True
    | .quasiStateConjectureIsAlreadyEstablished,
        .fermiPastaUlam1955FixedEndpointChain => True
    | .isolatedPulseFormulaResolvesCloseCollision,
        .zabuskyKruskal1965PeriodicKdVSolitons => True
    | .exactMomentumConservationImpliesExactNumericalEnergy,
        .zabuskyKruskal1965PeriodicKdVSolitons => True
    | .waveformNearReturnImpliesExactStateRecurrence,
        .zabuskyKruskal1965PeriodicKdVSolitons => True
    | .finiteKdVRunExcludesEventualThermalization,
        .zabuskyKruskal1965PeriodicKdVSolitons => True
    | _, _ => False

def physicalNumericalNearReturnInterpretationEstablishment :
    EstablishmentStatusContext
      PhysicalNumericalNearReturnInterpretiveClaim
        PhysicalNumericalNearReturnSource where
  establishedAt claim _ :=
    claim = .selectedObservableNearReturnIsEstablished

noncomputable def physicalFPUUnfixedEndpointControl :=
  { physicalFPU1955FixedEndpointReadout with
    leftEndpointDisplacement := 1 }

noncomputable def physicalFPUWrongQuadraticEquationControl :=
  { physicalFPU1955FixedEndpointReadout with accelerationValue := 10 }

noncomputable def physicalFPUMissingLinearControl :=
  { physicalFPU1955FixedEndpointReadout with
    linearControlRelativeError := 1 / 10 }

noncomputable def physicalFPUClaimedExactStateControl :=
  { physicalFPU1955FixedEndpointReadout with
    exactStateRecurrenceEstablished := true }

noncomputable def physicalFPUClaimedUniversalNonergodicityControl :=
  { physicalFPU1955FixedEndpointReadout with
    universalNonergodicityEstablished := true }

noncomputable def physicalKdVOmittedDispersionControl :=
  { physicalZK1965PeriodicKdVReadout with
    timeDerivativeValue := -2 }

noncomputable def physicalKdVZeroDispersionControl :=
  { physicalZK1965PeriodicKdVReadout with dispersionParameter := 0 }

noncomputable def physicalKdVWrongCosinePhaseControl :=
  { physicalZK1965PeriodicKdVReadout with
    initialProfileAtOrigin := -1 }

noncomputable def physicalKdVWrongPulseWidthControl :=
  { physicalZK1965PeriodicKdVReadout with pulseWidth := 1 }

noncomputable def physicalKdVClaimedResolvedInteractionControl :=
  { physicalZK1965PeriodicKdVReadout with
    closeInteractionResolved := true }

noncomputable def physicalKdVClaimedExactEnergyControl :=
  { physicalZK1965PeriodicKdVReadout with numericalEnergyDrift := 0 }

noncomputable def physicalKdVClaimedExactRecurrenceControl :=
  { physicalZK1965PeriodicKdVReadout with
    exactStateRecurrenceEstablished := true }

noncomputable def physicalKdVClaimedNoThermalizationControl :=
  { physicalZK1965PeriodicKdVReadout with
    eventualThermalizationExcluded := true }

theorem physical_fpu_fixed_endpoint_modal_recurrence_is_nonvacuous :
    PhysicalSourceNumericalNearReturnAt
        .fermiPastaUlam1955FixedEndpointChain
          physicalFPU1955FixedEndpointReadout ∧
      PhysicalFPUValidatedModalNearReturnAt
        physicalFPU1955FixedEndpointReadout := by
  have shared :
      PhysicalFiniteNumericalNearReturnAt
        physicalFPU1955FixedEndpointReadout := by
    norm_num [PhysicalFiniteNumericalNearReturnAt,
      physicalFPU1955FixedEndpointReadout]
    exact
      selected_near_return_model_exhibits_nonvacuous_validated_numerical_near_return
  have fpu :
      PhysicalFPUValidatedModalNearReturnAt
        physicalFPU1955FixedEndpointReadout := by
    norm_num [PhysicalFPUValidatedModalNearReturnAt,
      PhysicalFPUFixedEndpointQuadraticDynamicsAt,
      physicalFPU1955FixedEndpointReadout]
    exact shared
  refine ⟨⟨rfl, shared, ?_, Or.inl ⟨rfl, fpu⟩⟩, fpu⟩
  norm_num [PhysicalNumericalNearReturnSourceScopeAt,
    PhysicalFPUFiniteThermalizationScopeAt,
    physicalFPU1955FixedEndpointReadout]

theorem physical_zabusky_kruskal_periodic_kdv_recurrence_is_nonvacuous :
    PhysicalSourceNumericalNearReturnAt
        .zabuskyKruskal1965PeriodicKdVSolitons
          physicalZK1965PeriodicKdVReadout ∧
      PhysicalKdVWaveformNearRecurrenceAt
        physicalZK1965PeriodicKdVReadout := by
  have shared :
      PhysicalFiniteNumericalNearReturnAt
        physicalZK1965PeriodicKdVReadout := by
    norm_num [PhysicalFiniteNumericalNearReturnAt,
      physicalZK1965PeriodicKdVReadout]
    exact
      selected_near_return_model_exhibits_nonvacuous_validated_numerical_near_return
  have kdv :
      PhysicalKdVWaveformNearRecurrenceAt
        physicalZK1965PeriodicKdVReadout := by
    norm_num [PhysicalKdVWaveformNearRecurrenceAt,
      PhysicalKdVValidatedSolitonTrainAt,
      PhysicalKdVIsolatedPulseFormulaAt,
      PhysicalKdVNonlinearDispersiveEquationAt,
      physicalZK1965PeriodicKdVReadout]
    exact ⟨by norm_num, rfl, by norm_num,
      selected_near_return_model_exhibits_nonvacuous_validated_numerical_near_return⟩
  refine ⟨⟨rfl, shared, ?_, Or.inr ⟨rfl, kdv⟩⟩, kdv⟩
  norm_num [PhysicalNumericalNearReturnSourceScopeAt,
    physicalZK1965PeriodicKdVReadout]

theorem fixed_endpoint_chain_dynamics_is_distinct_from_periodic_kdv_balance :
    PhysicalFPUFixedEndpointQuadraticDynamicsAt
        physicalFPU1955FixedEndpointReadout ∧
      PhysicalKdVNonlinearDispersiveEquationAt
          physicalZK1965PeriodicKdVReadout ∧
        physicalFPU1955FixedEndpointReadout.system ≠
            physicalZK1965PeriodicKdVReadout.system ∧
          physicalFPU1955FixedEndpointReadout.observable ≠
              physicalZK1965PeriodicKdVReadout.observable ∧
            ¬PhysicalFPUFixedEndpointQuadraticDynamicsAt
                physicalFPUUnfixedEndpointControl ∧
              ¬PhysicalFPUFixedEndpointQuadraticDynamicsAt
                physicalFPUWrongQuadraticEquationControl := by
  obtain ⟨_, fpu⟩ :=
    physical_fpu_fixed_endpoint_modal_recurrence_is_nonvacuous
  obtain ⟨_, kdv⟩ :=
    physical_zabusky_kruskal_periodic_kdv_recurrence_is_nonvacuous
  refine ⟨fpu.1, kdv.1.1.1, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · norm_num [PhysicalFPUFixedEndpointQuadraticDynamicsAt,
      physicalFPUUnfixedEndpointControl,
      physicalFPU1955FixedEndpointReadout]
  · norm_num [PhysicalFPUFixedEndpointQuadraticDynamicsAt,
      physicalFPUWrongQuadraticEquationControl,
      physicalFPU1955FixedEndpointReadout]

theorem first_mode_energy_return_and_linear_control_do_not_fix_full_state :
    PhysicalFPUValidatedModalNearReturnAt
        physicalFPU1955FixedEndpointReadout ∧
      physicalFPU1955FixedEndpointReadout.firstModeReturnEnergy =
          99 / 100 *
            physicalFPU1955FixedEndpointReadout.firstModeInitialEnergy ∧
        physicalFPU1955FixedEndpointReadout.fullStateResidual ≠ 0 ∧
          ¬PhysicalFPUValidatedModalNearReturnAt
              physicalFPUMissingLinearControl ∧
            ¬PhysicalFiniteNumericalNearReturnAt
              physicalFPUClaimedExactStateControl := by
  obtain ⟨_, fpu⟩ :=
    physical_fpu_fixed_endpoint_modal_recurrence_is_nonvacuous
  refine ⟨fpu, ?_, ?_, ?_, ?_⟩
  · norm_num [physicalFPU1955FixedEndpointReadout]
  · norm_num [physicalFPU1955FixedEndpointReadout]
  · norm_num [PhysicalFPUValidatedModalNearReturnAt,
      physicalFPUMissingLinearControl,
      physicalFPU1955FixedEndpointReadout]
  · norm_num [PhysicalFiniteNumericalNearReturnAt,
      physicalFPUClaimedExactStateControl,
      physicalFPU1955FixedEndpointReadout]

theorem finite_selected_force_laws_do_not_exclude_later_equipartition :
    PhysicalFPUFiniteThermalizationScopeAt
        physicalFPU1955FixedEndpointReadout ∧
      physicalFPU1955FixedEndpointReadout.selectedNonEquipartitionCount =
          3 ∧
        physicalFPU1955FixedEndpointReadout.comparisonNonEquipartitionCount <
            physicalFPU1955FixedEndpointReadout.comparisonRunCount ∧
          physicalFPU1955FixedEndpointReadout.laterEquipartitionDeficit = 0 ∧
            ¬PhysicalFPUFiniteThermalizationScopeAt
              physicalFPUClaimedUniversalNonergodicityControl := by
  obtain ⟨source, _⟩ :=
    physical_fpu_fixed_endpoint_modal_recurrence_is_nonvacuous
  refine ⟨source.2.2.1, ?_, ?_, ?_, ?_⟩
  · rfl
  · norm_num [physicalFPU1955FixedEndpointReadout]
  · rfl
  · norm_num [PhysicalFPUFiniteThermalizationScopeAt,
      physicalFPUClaimedUniversalNonergodicityControl,
      physicalFPU1955FixedEndpointReadout]

theorem kdv_balance_needs_both_dispersion_and_selected_cosine_phase :
    PhysicalKdVNonlinearDispersiveEquationAt
        physicalZK1965PeriodicKdVReadout ∧
      physicalZK1965PeriodicKdVReadout.dispersionParameter = 11 / 500 ∧
        ¬PhysicalKdVNonlinearDispersiveEquationAt
            physicalKdVOmittedDispersionControl ∧
          ¬PhysicalKdVNonlinearDispersiveEquationAt
              physicalKdVZeroDispersionControl ∧
            ¬PhysicalKdVNonlinearDispersiveEquationAt
              physicalKdVWrongCosinePhaseControl := by
  obtain ⟨_, kdv⟩ :=
    physical_zabusky_kruskal_periodic_kdv_recurrence_is_nonvacuous
  refine ⟨kdv.1.1.1, ?_, ?_, ?_, ?_⟩
  · norm_num [physicalZK1965PeriodicKdVReadout]
  · norm_num [PhysicalKdVNonlinearDispersiveEquationAt,
      physicalKdVOmittedDispersionControl,
      physicalZK1965PeriodicKdVReadout]
  · norm_num [PhysicalKdVNonlinearDispersiveEquationAt,
      physicalKdVZeroDispersionControl,
      physicalZK1965PeriodicKdVReadout]
  · norm_num [PhysicalKdVNonlinearDispersiveEquationAt,
      physicalKdVWrongCosinePhaseControl,
      physicalZK1965PeriodicKdVReadout]

theorem isolated_soliton_width_speed_and_eight_pulses_do_not_resolve_overlap :
    PhysicalKdVIsolatedPulseFormulaAt
        physicalZK1965PeriodicKdVReadout ∧
      physicalZK1965PeriodicKdVReadout.pulseCount = 8 ∧
        physicalZK1965PeriodicKdVReadout.closeInteractionResolved = false ∧
          ¬PhysicalKdVIsolatedPulseFormulaAt
              physicalKdVWrongPulseWidthControl ∧
            ¬PhysicalKdVValidatedSolitonTrainAt
              physicalKdVClaimedResolvedInteractionControl := by
  obtain ⟨_, kdv⟩ :=
    physical_zabusky_kruskal_periodic_kdv_recurrence_is_nonvacuous
  refine ⟨kdv.1.1, rfl, rfl, ?_, ?_⟩
  · norm_num [PhysicalKdVIsolatedPulseFormulaAt,
      physicalKdVWrongPulseWidthControl,
      physicalZK1965PeriodicKdVReadout]
  · norm_num [PhysicalKdVValidatedSolitonTrainAt,
      physicalKdVClaimedResolvedInteractionControl,
      physicalZK1965PeriodicKdVReadout]

theorem exact_kdv_momentum_does_not_imply_exact_numerical_energy :
    PhysicalKdVValidatedSolitonTrainAt
        physicalZK1965PeriodicKdVReadout ∧
      physicalZK1965PeriodicKdVReadout.momentumDrift = 0 ∧
        physicalZK1965PeriodicKdVReadout.numericalEnergyDrift = 1 / 100000 ∧
          ¬PhysicalKdVValidatedSolitonTrainAt
            physicalKdVClaimedExactEnergyControl := by
  obtain ⟨_, kdv⟩ :=
    physical_zabusky_kruskal_periodic_kdv_recurrence_is_nonvacuous
  refine ⟨kdv.1, rfl, ?_, ?_⟩
  · norm_num [physicalZK1965PeriodicKdVReadout]
  · norm_num [PhysicalKdVValidatedSolitonTrainAt,
      physicalKdVClaimedExactEnergyControl,
      physicalZK1965PeriodicKdVReadout]

theorem successive_waveform_near_returns_do_not_establish_exact_recurrence :
    PhysicalKdVWaveformNearRecurrenceAt
        physicalZK1965PeriodicKdVReadout ∧
      physicalZK1965PeriodicKdVReadout.recurrenceTime = 304 / 10 ∧
        physicalZK1965PeriodicKdVReadout.firstProfileResidual <
            physicalZK1965PeriodicKdVReadout.secondProfileResidual ∧
          ¬PhysicalKdVWaveformNearRecurrenceAt
              physicalKdVClaimedExactRecurrenceControl ∧
            ¬PhysicalKdVWaveformNearRecurrenceAt
              physicalKdVClaimedNoThermalizationControl := by
  obtain ⟨_, kdv⟩ :=
    physical_zabusky_kruskal_periodic_kdv_recurrence_is_nonvacuous
  refine ⟨kdv, ?_, ?_, ?_, ?_⟩
  · norm_num [physicalZK1965PeriodicKdVReadout]
  · norm_num [physicalZK1965PeriodicKdVReadout]
  · norm_num [PhysicalKdVWaveformNearRecurrenceAt,
      physicalKdVClaimedExactRecurrenceControl,
      physicalZK1965PeriodicKdVReadout]
  · norm_num [PhysicalKdVWaveformNearRecurrenceAt,
      physicalKdVClaimedNoThermalizationControl,
      physicalZK1965PeriodicKdVReadout]

theorem numerical_near_return_source_overclaims_remain_epistemically_open :
    physicalNumericalNearReturnInterpretationPossibility.TentativeAt
        physicalNumericalNearReturnInterpretationEstablishment
          .modalEnergyReturnImpliesExactFullStateRecurrence
            .fermiPastaUlam1955FixedEndpointChain ∧
      physicalNumericalNearReturnInterpretationPossibility.TentativeAt
          physicalNumericalNearReturnInterpretationEstablishment
            .finiteChainEvidenceProvesUniversalNonergodicity
              .fermiPastaUlam1955FixedEndpointChain ∧
        physicalNumericalNearReturnInterpretationPossibility.TentativeAt
            physicalNumericalNearReturnInterpretationEstablishment
              .isolatedPulseFormulaResolvesCloseCollision
                .zabuskyKruskal1965PeriodicKdVSolitons ∧
          physicalNumericalNearReturnInterpretationPossibility.TentativeAt
              physicalNumericalNearReturnInterpretationEstablishment
                .exactMomentumConservationImpliesExactNumericalEnergy
                  .zabuskyKruskal1965PeriodicKdVSolitons ∧
            physicalNumericalNearReturnInterpretationPossibility.TentativeAt
                physicalNumericalNearReturnInterpretationEstablishment
                  .finiteKdVRunExcludesEventualThermalization
                    .zabuskyKruskal1965PeriodicKdVSolitons := by
  simp [PossibilityStatusContext.TentativeAt,
    physicalNumericalNearReturnInterpretationPossibility,
    physicalNumericalNearReturnInterpretationEstablishment]

theorem
    numerical_near_returns_distinguish_fpu_chains_kdv_solitons_observables_validation_recurrence_and_thermalization_scope :
    PhysicalSourceNumericalNearReturnAt
        .fermiPastaUlam1955FixedEndpointChain
          physicalFPU1955FixedEndpointReadout ∧
      PhysicalSourceNumericalNearReturnAt
          .zabuskyKruskal1965PeriodicKdVSolitons
            physicalZK1965PeriodicKdVReadout ∧
        physicalFPU1955FixedEndpointReadout.observable ≠
            physicalZK1965PeriodicKdVReadout.observable ∧
          physicalFPU1955FixedEndpointReadout.firstModeReturnEnergy =
              99 / 100 *
                physicalFPU1955FixedEndpointReadout.firstModeInitialEnergy ∧
            physicalFPU1955FixedEndpointReadout.fullStateResidual ≠ 0 ∧
              physicalZK1965PeriodicKdVReadout.pulseCount = 8 ∧
                physicalZK1965PeriodicKdVReadout.momentumDrift = 0 ∧
                  physicalZK1965PeriodicKdVReadout.numericalEnergyDrift =
                      1 / 100000 ∧
                    physicalZK1965PeriodicKdVReadout.firstProfileResidual <
                        physicalZK1965PeriodicKdVReadout.secondProfileResidual ∧
                      physicalZK1965PeriodicKdVReadout.eventualThermalizationExcluded =
                        false := by
  obtain ⟨fpu, _⟩ :=
    physical_fpu_fixed_endpoint_modal_recurrence_is_nonvacuous
  obtain ⟨kdv, _⟩ :=
    physical_zabusky_kruskal_periodic_kdv_recurrence_is_nonvacuous
  refine ⟨fpu, kdv, ?_, ?_, ?_, rfl, rfl, ?_, ?_, rfl⟩
  · decide
  · norm_num [physicalFPU1955FixedEndpointReadout]
  · norm_num [physicalFPU1955FixedEndpointReadout]
  · norm_num [physicalZK1965PeriodicKdVReadout]
  · norm_num [physicalZK1965PeriodicKdVReadout]

/--
The fixed-endpoint finite FPU chain and periodic KdV soliton computation
retain distinct systems, return observables, validation protocols, selected
numerical values, approximate recurrence criteria, and open asymptotic
scope. An inhabited validated near return and both sourced child explanations
still cannot supply an absent source-local joining derivation.
-/
theorem
    completed_validated_numerical_near_return_and_child_sources_without_handoff_derivation_have_no_source_sensitive_composition :
    physicalFPU1955FixedEndpointReadout.source ≠
        physicalZK1965PeriodicKdVReadout.source ∧
      physicalFPU1955FixedEndpointReadout.system ≠
          physicalZK1965PeriodicKdVReadout.system ∧
        physicalFPU1955FixedEndpointReadout.observable ≠
            physicalZK1965PeriodicKdVReadout.observable ∧
          physicalFPU1955FixedEndpointReadout.validation ≠
              physicalZK1965PeriodicKdVReadout.validation ∧
            physicalFPU1955FixedEndpointReadout.particleCount = 32 ∧
              physicalFPU1955FixedEndpointReadout.computationalCycleCount =
                  30000 ∧
                10 * physicalFPU1955FixedEndpointReadout.nonlinearForceValue =
                    physicalFPU1955FixedEndpointReadout.linearForceValue ∧
                  physicalFPU1955FixedEndpointReadout.firstModeInitialEnergy =
                      100 ∧
                    physicalFPU1955FixedEndpointReadout.firstModeReturnEnergy =
                        99 ∧
                      physicalFPU1955FixedEndpointReadout.firstModeRelativeTolerance =
                          (1 : Real) / 100 ∧
                        physicalFPU1955FixedEndpointReadout.linearControlRelativeError =
                            (1 : Real) / 100 ∧
                          physicalFPU1955FixedEndpointReadout.fullStateResidual =
                              1 ∧
                            physicalZK1965PeriodicKdVReadout.dispersionParameter =
                                (11 : Real) / 500 ∧
                              physicalZK1965PeriodicKdVReadout.spatialPeriod =
                                  2 ∧
                                physicalZK1965PeriodicKdVReadout.pulseCount =
                                    8 ∧
                                  physicalZK1965PeriodicKdVReadout.momentumDrift =
                                      0 ∧
                                    physicalZK1965PeriodicKdVReadout.numericalEnergyDrift =
                                        (1 : Real) / 100000 ∧
                                      physicalZK1965PeriodicKdVReadout.recurrenceTime =
                                          (304 : Real) / 10 ∧
                                        physicalZK1965PeriodicKdVReadout.firstProfileResidual <
                                            physicalZK1965PeriodicKdVReadout.secondProfileResidual ∧
                                          physicalZK1965PeriodicKdVReadout.closeInteractionResolved =
                                              false ∧
                                            physicalZK1965PeriodicKdVReadout.eventualThermalizationExcluded =
                                                false ∧
                                              selectedSemanticsModel.NonvacuousValidatedNumericalNearReturnAt ∧
                                                (selectedSemanticsContext.toValidatedNumericalPredictionContext
                                                  |>.DirectSourceStructuralValidatedNumericalPredictionExplanationAt
                                                    (selectedSemanticsContext
                                                      |>.validatedNumericalPredictionModelAt
                                                        selectedSemanticsModel)
                                                      () (fun _ : Unit => True)) ∧
                                                  (selectedSemanticsContext
                                                    |>.DirectSourceStructuralValidatedNumericalNearReturnExplanationAt
                                                      selectedSemanticsModel
                                                        () (fun _ : Unit => True)) ∧
                                                    ¬(selectedSemanticsContext
                                                      |>.SourceSensitivePredictionSupportedNumericalNearReturnAt
                                                        (selectedSemanticsContext
                                                          |>.validatedNumericalPredictionModelAt
                                                            selectedSemanticsModel)
                                                          selectedSemanticsModel
                                                            () (fun _ : Unit => True)
                                                            () (fun _ : Unit => True)
                                                            () (fun _ : Unit => False)) := by
  have nearReturn :=
    selected_near_return_model_exhibits_nonvacuous_validated_numerical_near_return
  have established :
      selectedSemanticsContext.EstablishedValidatedNumericalNearReturnAt
        selectedSemanticsModel :=
    ⟨rfl, nearReturn⟩
  have returnRoute :=
    selectedSemanticsContext
      |>.established_near_return_exposes_complete_route established
  have predictionRoute :=
    selectedSemanticsContext
      |>.near_return_route_realizes_validated_numerical_prediction_route
        returnRoute
  have predictionExplanation :=
    selectedSemanticsContext.toValidatedNumericalPredictionContext
      |>.source_derivation_and_applicable_route_realize_source_structural_validated_numerical_prediction_explanation
        () (fun _ : Unit => True) trivial predictionRoute
  have returnExplanation :=
    selectedSemanticsContext
      |>.source_derivation_and_applicable_route_realize_source_structural_validated_numerical_near_return_explanation
        () (fun _ : Unit => True) trivial returnRoute
  refine
    ⟨by decide, by decide, by decide, by decide,
      rfl, rfl, ?_, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl,
      nearReturn, predictionExplanation, returnExplanation, ?_⟩
  · norm_num [physicalFPU1955FixedEndpointReadout]
  · norm_num [physicalZK1965PeriodicKdVReadout]
  · intro composition
    exact
      selectedSemanticsContext
        |>.source_sensitive_numerical_near_return_exposes_handoff_derivation
          composition

end Countermodels

end ValidatedNumericalNearReturnContext

end PhysicsLogic.Framework
