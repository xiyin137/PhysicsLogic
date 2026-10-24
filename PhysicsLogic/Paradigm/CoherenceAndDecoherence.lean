/-!
# Coherence, Prediction, and Outcome Actualization

Prediction-level discrimination between a coherent combination and a
statistical-mixture comparator is kept separate from realization-level
outcome actualization.  A paper may use either contract without inventing
preparation, reduction, mechanism, or ensemble semantics belonging to the
other.

Generic nonselective-reduction, decoherence-to-mixture, proper-mixture bridge,
and preparation-identifiability prototypes are archived until independent
papers require the same contracts.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.CoherenceAndDecoherence

universe uState uComponent uMeasurement uOutcome uMechanism uRealization
  uRegime

/-- Prediction semantics shared by coherence and preparation comparisons. -/
structure PredictionContext
    (State : Type uState) (Measurement : Type uMeasurement)
    (Outcome : Type uOutcome) (Regime : Type uRegime) where
  predicts : State → Measurement → Outcome → Regime → Prop

/--
A coherent-combination relation and a statistical-mixture comparator over one
prediction context.  Neither relation asserts that the comparator was
physically prepared.
-/
structure CoherenceContext
    (State : Type uState) (Component : Type uComponent)
    (Measurement : Type uMeasurement) (Outcome : Type uOutcome)
    (Regime : Type uRegime) where
  predictions : PredictionContext State Measurement Outcome Regime
  coherentCombination : State → Component → Component → Prop
  statisticalMixture : State → Component → Component → Prop

/-- Possible and actual outcomes for concrete realizations of one mechanism. -/
structure OutcomeActualizationContext
    (State : Type uState) (Outcome : Type uOutcome)
    (Mechanism : Type uMechanism) (Realization : Type uRealization)
    (Regime : Type uRegime) where
  possibleOutcome : State → Outcome → Regime → Prop
  realizesMechanism : Realization → State → Mechanism → Regime → Prop
  actualOutcomeIn : Realization → Outcome → Regime → Prop

variable
  {State : Type uState} {Component : Type uComponent}
  {Measurement : Type uMeasurement} {Outcome : Type uOutcome}
  {Mechanism : Type uMechanism} {Realization : Type uRealization}
  {Regime : Type uRegime}

namespace PredictionContext

def PredictionEquivalentIn
    (context : PredictionContext State Measurement Outcome Regime)
    (left right : State) (regime : Regime)
    (sector : Measurement → Prop) : Prop :=
  ∀ measurement,
    sector measurement →
      ∀ outcome,
        context.predicts left measurement outcome regime ↔
          context.predicts right measurement outcome regime

/-- One selected measurement and outcome distinguish two descriptions. -/
def PredictionDistinctionIn
    (context : PredictionContext State Measurement Outcome Regime)
    (left right : State) (regime : Regime)
    (sector : Measurement → Prop) : Prop :=
  ∃ measurement outcome,
    sector measurement ∧
      ((context.predicts left measurement outcome regime ∧
          ¬context.predicts right measurement outcome regime) ∨
        (context.predicts right measurement outcome regime ∧
          ¬context.predicts left measurement outcome regime))

end PredictionContext

namespace CoherenceContext

def PredictionEquivalentIn
    (context : CoherenceContext State Component Measurement Outcome Regime)
    (left right : State) (regime : Regime)
    (sector : Measurement → Prop) : Prop :=
  context.predictions.PredictionEquivalentIn left right regime sector

/--
The selected states really instantiate coherent and mixture descriptions of
the same two components, and a selected prediction distinguishes them.
-/
def InterferenceWitnessAgainst
    (context : CoherenceContext State Component Measurement Outcome Regime)
    (coherent mixture : State) (left right : Component)
    (regime : Regime) (sector : Measurement → Prop) : Prop :=
  context.coherentCombination coherent left right ∧
    context.statisticalMixture mixture left right ∧
      context.predictions.PredictionDistinctionIn
        coherent mixture regime sector

end CoherenceContext

namespace OutcomeActualizationContext

def MultiplePossibleOutcomesAt
    (context :
      OutcomeActualizationContext State Outcome Mechanism Realization Regime)
    (state : State) (regime : Regime) : Prop :=
  ∃ first second,
    context.possibleOutcome state first regime ∧
      context.possibleOutcome state second regime ∧ first ≠ second

def UniqueActualOutcomeIn
    (context :
      OutcomeActualizationContext State Outcome Mechanism Realization Regime)
    (realization : Realization) (regime : Regime) : Prop :=
  ∃ outcome,
    context.actualOutcomeIn realization outcome regime ∧
      ∀ candidate,
        context.actualOutcomeIn realization candidate regime →
          candidate = outcome

/--
A concrete realization of the mechanism actualizes exactly one outcome that
was possible according to the original state. Other outcomes may remain
possible in other realizations.
-/
def SelectsUniquePossibleOutcomeIn
    (context :
      OutcomeActualizationContext State Outcome Mechanism Realization Regime)
    (original : State) (mechanism : Mechanism)
    (realization : Realization) (regime : Regime) : Prop :=
  context.realizesMechanism realization original mechanism regime ∧
    ∃ outcome,
      context.possibleOutcome original outcome regime ∧
        context.actualOutcomeIn realization outcome regime ∧
          ∀ candidate,
            context.actualOutcomeIn realization candidate regime →
              candidate = outcome

end OutcomeActualizationContext

theorem interference_witness_excludes_prediction_equivalence
    (context : CoherenceContext State Component Measurement Outcome Regime)
    (coherent mixture : State) (left right : Component)
    (regime : Regime) (sector : Measurement → Prop)
    (interference :
      context.InterferenceWitnessAgainst
        coherent mixture left right regime sector) :
    ¬context.PredictionEquivalentIn coherent mixture regime sector := by
  intro equivalent
  rcases interference.2.2 with
    ⟨measurement, outcome, selected, differs⟩
  have agreement := equivalent measurement selected outcome
  rcases differs with coherentOnly | mixtureOnly
  · exact coherentOnly.2 (agreement.1 coherentOnly.1)
  · exact mixtureOnly.2 (agreement.2 mixtureOnly.1)

theorem interference_witness_exposes_coherent_and_mixture_descriptions
    (context : CoherenceContext State Component Measurement Outcome Regime)
    (coherent mixture : State) (left right : Component)
    (regime : Regime) (sector : Measurement → Prop)
    (interference :
      context.InterferenceWitnessAgainst
        coherent mixture left right regime sector) :
    context.coherentCombination coherent left right ∧
      context.statisticalMixture mixture left right :=
  ⟨interference.1, interference.2.1⟩

theorem selected_realization_has_unique_actual_outcome
    (context :
      OutcomeActualizationContext State Outcome Mechanism Realization Regime)
    (original : State) (mechanism : Mechanism)
    (realization : Realization) (regime : Regime)
    (selection :
      context.SelectsUniquePossibleOutcomeIn
        original mechanism realization regime) :
    context.UniqueActualOutcomeIn realization regime := by
  rcases selection.2 with ⟨outcome, _possible, actual, unique⟩
  exact ⟨outcome, actual, unique⟩

namespace Countermodels

inductive TestState where
  | coherent
  | phaseErasedMixture
  | control
deriving DecidableEq

inductive TestComponent where
  | left
  | right
  | control
deriving DecidableEq

inductive TestMeasurement where
  | fringe
  | pointer
  | control
deriving DecidableEq

inductive TestOutcome where
  | bright
  | dark
  | control
deriving DecidableEq

inductive TestRegime where
  | interference
  | measurement
  | control
deriving DecidableEq

def coherenceModel :
    CoherenceContext
      TestState TestComponent TestMeasurement TestOutcome TestRegime where
  predictions :=
    { predicts
        | .coherent, .fringe, .bright, .interference => True
        | .phaseErasedMixture, .fringe, .dark, .interference => True
        | .coherent, .pointer, .bright, .measurement => True
        | .phaseErasedMixture, .pointer, .bright, .measurement => True
        | .control, .control, .control, .control => True
        | _, _, _, _ => False }
  coherentCombination
    | .coherent, .left, .right => True
    | .control, .control, .control => True
    | _, _, _ => False
  statisticalMixture
    | .phaseErasedMixture, .left, .right => True
    | .control, .control, .control => True
    | _, _, _ => False

theorem coherent_state_interferes_against_phase_erased_mixture :
    coherenceModel.InterferenceWitnessAgainst
      .coherent .phaseErasedMixture .left .right .interference
        (fun measurement => measurement = .fringe) := by
  refine ⟨trivial, trivial, ?_⟩
  exact ⟨.fringe, .bright, rfl, Or.inl ⟨trivial, id⟩⟩

theorem bare_prediction_distinction_does_not_supply_coherence_semantics :
    coherenceModel.predictions.PredictionDistinctionIn
        .coherent .phaseErasedMixture .interference
          (fun measurement => measurement = .fringe) ∧
      ¬coherenceModel.coherentCombination
        .phaseErasedMixture .left .right := by
  constructor
  · exact ⟨.fringe, .bright, rfl, Or.inl ⟨trivial, id⟩⟩
  · exact id

theorem coherence_roles_distinguish_states_measurements_outcomes_and_regimes :
    coherenceModel.predictions.predicts
        .coherent .fringe .bright .interference ∧
      ¬coherenceModel.predictions.predicts
        .phaseErasedMixture .fringe .bright .interference ∧
      coherenceModel.predictions.predicts
        .phaseErasedMixture .fringe .dark .interference ∧
      coherenceModel.predictions.predicts
        .coherent .pointer .bright .measurement ∧
      coherenceModel.predictions.predicts
        .phaseErasedMixture .pointer .bright .measurement ∧
      ¬coherenceModel.predictions.predicts
        .coherent .pointer .bright .interference ∧
      coherenceModel.coherentCombination .control .control .control ∧
      coherenceModel.statisticalMixture .control .control .control ∧
      coherenceModel.predictions.predicts
        .control .control .control .control := by
  simp [coherenceModel]

inductive TestMechanism where
  | selected
  | control
deriving DecidableEq

inductive TestRealization where
  | unresolved
  | leftRun
  | rightRun
  | controlRun
deriving DecidableEq

def actualizationModel :
    OutcomeActualizationContext
      TestState TestOutcome TestMechanism TestRealization TestRegime where
  possibleOutcome
    | .coherent, .dark, .measurement => True
    | .coherent, .bright, .measurement => True
    | .control, .control, .control => True
    | _, _, _ => False
  realizesMechanism
    | .leftRun, .coherent, .selected, .measurement => True
    | .rightRun, .coherent, .selected, .measurement => True
    | .controlRun, .control, .control, .control => True
    | _, _, _, _ => False
  actualOutcomeIn
    | .unresolved, .dark, .measurement => True
    | .unresolved, .bright, .measurement => True
    | .leftRun, .dark, .measurement => True
    | .rightRun, .bright, .measurement => True
    | .controlRun, .control, .control => True
    | _, _, _ => False

theorem unresolved_realization_has_no_unique_actual_outcome :
    ¬actualizationModel.UniqueActualOutcomeIn .unresolved .measurement := by
  intro unique
  rcases unique with ⟨outcome, _actual, only⟩
  have darkEquals : TestOutcome.dark = outcome := only .dark trivial
  have brightEquals : TestOutcome.bright = outcome := only .bright trivial
  exact TestOutcome.noConfusion (darkEquals.trans brightEquals.symm)

theorem state_has_multiple_possible_outcomes :
    actualizationModel.MultiplePossibleOutcomesAt .coherent .measurement :=
  ⟨.dark, .bright, trivial, trivial, by decide⟩

theorem left_realization_selects_one_possible_outcome :
    actualizationModel.SelectsUniquePossibleOutcomeIn
      .coherent .selected .leftRun .measurement := by
  refine ⟨trivial, .dark, trivial, trivial, ?_⟩
  intro candidate actual
  cases candidate <;> simp [actualizationModel] at actual ⊢

theorem right_realization_selects_one_possible_outcome :
    actualizationModel.SelectsUniquePossibleOutcomeIn
      .coherent .selected .rightRun .measurement := by
  refine ⟨trivial, .bright, trivial, trivial, ?_⟩
  intro candidate actual
  cases candidate <;> simp [actualizationModel] at actual ⊢

theorem multiple_possibilities_coexist_with_one_actual_outcome_per_run :
    actualizationModel.MultiplePossibleOutcomesAt .coherent .measurement ∧
      actualizationModel.UniqueActualOutcomeIn .leftRun .measurement ∧
        actualizationModel.UniqueActualOutcomeIn .rightRun .measurement :=
  ⟨state_has_multiple_possible_outcomes,
    selected_realization_has_unique_actual_outcome
      actualizationModel .coherent .selected .leftRun .measurement
        left_realization_selects_one_possible_outcome,
    selected_realization_has_unique_actual_outcome
      actualizationModel .coherent .selected .rightRun .measurement
        right_realization_selects_one_possible_outcome⟩

theorem possible_outcomes_do_not_select_an_actual_outcome :
    actualizationModel.MultiplePossibleOutcomesAt .coherent .measurement ∧
      ¬actualizationModel.UniqueActualOutcomeIn .unresolved .measurement :=
  ⟨state_has_multiple_possible_outcomes,
    unresolved_realization_has_no_unique_actual_outcome⟩

theorem actualization_roles_distinguish_states_outcomes_mechanisms_and_regimes :
    actualizationModel.possibleOutcome .coherent .dark .measurement ∧
      actualizationModel.possibleOutcome .coherent .bright .measurement ∧
      ¬actualizationModel.possibleOutcome .phaseErasedMixture .dark .measurement ∧
      ¬actualizationModel.possibleOutcome .coherent .dark .interference ∧
      actualizationModel.realizesMechanism
        .leftRun .coherent .selected .measurement ∧
      ¬actualizationModel.realizesMechanism
        .leftRun .coherent .control .measurement ∧
      actualizationModel.actualOutcomeIn .leftRun .dark .measurement ∧
      ¬actualizationModel.actualOutcomeIn .leftRun .bright .measurement ∧
      actualizationModel.possibleOutcome .control .control .control ∧
      actualizationModel.realizesMechanism
        .controlRun .control .control .control ∧
      actualizationModel.actualOutcomeIn .controlRun .control .control := by
  simp [actualizationModel]

end Countermodels

end PhysicsLogic.Paradigm.CoherenceAndDecoherence
