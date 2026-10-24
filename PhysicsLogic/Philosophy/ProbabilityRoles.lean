/-!
# Predictive Probability, Chance, Frequency, and Typicality

Numerically equal quantities can occupy different predictive, physical,
population, and empirical roles. Typicality is a measure-relative selection
relation and is not identified with dynamical probability, empirical frequency,
or universal truth. Epistemic probability remains paper-local until independent
papers require one shared semantic contract.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.ProbabilityRoles

universe uBasis uState uEvent uNumber uEnsemble uSample uRegime

/-- A theory- or model-indexed numerical prediction for an event. -/
structure PredictiveProbabilityContext
    (Basis : Type uBasis) (Event : Type uEvent)
    (Number : Type uNumber) (Regime : Type uRegime) where
  predictiveProbability : Basis → Event → Number → Regime → Prop

/--
A physical chance assignment, kept separate from a prediction of it. The
paper-selected value may be a dimensionless probability or a rate parameter.
-/
structure ObjectiveChanceContext
    (State : Type uState) (Event : Type uEvent)
    (Number : Type uNumber) (Regime : Type uRegime) where
  objectiveChance : State → Event → Number → Regime → Prop

/-- A probability distribution assigned to a statistical population. -/
structure EnsembleProbabilityContext
    (Ensemble : Type uEnsemble) (Event : Type uEvent)
    (Number : Type uNumber) (Regime : Type uRegime) where
  ensembleProbability : Ensemble → Event → Number → Regime → Prop

/-- An empirical relative frequency in an observed or selected sample. -/
structure EnsembleFrequencyContext
    (Sample : Type uSample) (Event : Type uEvent)
    (Number : Type uNumber) (Regime : Type uRegime) where
  ensembleFrequency : Sample → Event → Number → Regime → Prop

/-- A prediction becomes an objective chance only through a selected bridge. -/
def PredictiveChanceBridgeAt
    {Basis : Type uBasis} {State : Type uState}
    {Event : Type uEvent} {Number : Type uNumber}
    {Regime : Type uRegime}
    (prediction : PredictiveProbabilityContext Basis Event Number Regime)
    (chance : ObjectiveChanceContext State Event Number Regime)
    (basis : Basis) (state : State) (regime : Regime) : Prop :=
  ∀ event number,
    prediction.predictiveProbability basis event number regime →
      chance.objectiveChance state event number regime

theorem predictive_probability_establishes_chance_through_explicit_bridge
    {Basis : Type uBasis} {State : Type uState}
    {Event : Type uEvent} {Number : Type uNumber}
    {Regime : Type uRegime}
    (prediction : PredictiveProbabilityContext Basis Event Number Regime)
    (chance : ObjectiveChanceContext State Event Number Regime)
    (basis : Basis) (state : State) (regime : Regime)
    (bridge : PredictiveChanceBridgeAt prediction chance basis state regime)
    (event : Event) (number : Number)
    (predicted : prediction.predictiveProbability basis event number regime) :
    chance.objectiveChance state event number regime :=
  bridge event number predicted

/-- An ensemble assignment predicts an observed frequency only through a bridge. -/
def EnsembleFrequencyBridgeAt
    {Ensemble : Type uEnsemble} {Sample : Type uSample}
    {Event : Type uEvent} {Number : Type uNumber}
    {Regime : Type uRegime}
    (probability : EnsembleProbabilityContext Ensemble Event Number Regime)
    (frequency : EnsembleFrequencyContext Sample Event Number Regime)
    (ensemble : Ensemble) (sample : Sample) (regime : Regime) : Prop :=
  ∀ event number,
    probability.ensembleProbability ensemble event number regime →
      frequency.ensembleFrequency sample event number regime

theorem ensemble_probability_establishes_frequency_through_explicit_bridge
    {Ensemble : Type uEnsemble} {Sample : Type uSample}
    {Event : Type uEvent} {Number : Type uNumber}
    {Regime : Type uRegime}
    (probability : EnsembleProbabilityContext Ensemble Event Number Regime)
    (frequency : EnsembleFrequencyContext Sample Event Number Regime)
    (ensemble : Ensemble) (sample : Sample) (regime : Regime)
    (bridge :
      EnsembleFrequencyBridgeAt probability frequency ensemble sample regime)
    (event : Event) (number : Number)
    (assigned : probability.ensembleProbability ensemble event number regime) :
    frequency.ensembleFrequency sample event number regime :=
  bridge event number assigned

universe uTypicalState uProperty uTypicalEnsemble

/--
The minimal semantics of typicality. `propertyTypicalFor` can mean measure
one, overwhelming measure, or another paper-specified small-exception notion;
the bridge states how that notion licenses a claim about a typical state.
-/
structure TypicalitySelectionContext
    (State : Type uTypicalState) (Property : Type uProperty)
    (Measure : Type uTypicalEnsemble) where
  typical : Measure → State → Prop
  hasProperty : State → Property → Prop
  propertyTypicalFor : Measure → Property → Prop

variable
  {TypicalState : Type uTypicalState} {Property : Type uProperty}
  {TypicalMeasure : Type uTypicalEnsemble}

def TypicalitySelectionContext.TypicalPropertyBridge
    (context :
      TypicalitySelectionContext TypicalState Property TypicalMeasure) :
    Prop :=
  ∀ measure property,
    context.propertyTypicalFor measure property →
      ∀ state,
        context.typical measure state →
          context.hasProperty state property

def TypicalitySelectionContext.UniversalProperty
    (context :
      TypicalitySelectionContext TypicalState Property TypicalMeasure)
    (property : Property) : Prop :=
  ∀ state, context.hasProperty state property

/-- Typicality is nonvacuous only when the selected measure has a typical state. -/
def TypicalitySelectionContext.TypicalStateScopeInhabitedFor
    (context :
      TypicalitySelectionContext TypicalState Property TypicalMeasure)
    (measure : TypicalMeasure) : Prop :=
  ∃ state, context.typical measure state

def TypicalitySelectionContext.NonvacuousTypicalPropertyFor
    (context :
      TypicalitySelectionContext TypicalState Property TypicalMeasure)
    (measure : TypicalMeasure) (property : Property) : Prop :=
  context.propertyTypicalFor measure property ∧
    context.TypicalStateScopeInhabitedFor measure

/-- One selected state must satisfy all properties licensed at that measure.
Separate high-probability statements do not themselves provide this bridge. -/
theorem typical_property_bridge_iff_selected_state_soundness
    (context :
      TypicalitySelectionContext TypicalState Property TypicalMeasure) :
    context.TypicalPropertyBridge ↔
      ∀ measure state, context.typical measure state →
        ∀ property, context.propertyTypicalFor measure property →
          context.hasProperty state property := by
  constructor
  · intro bridge measure state selected property licensed
    exact bridge measure property licensed state selected
  · intro sound measure property licensed state selected
    exact sound measure state selected property licensed

theorem sound_nonempty_selection_has_simultaneous_properties
    (context :
      TypicalitySelectionContext TypicalState Property TypicalMeasure)
    (measure : TypicalMeasure)
    (bridge : context.TypicalPropertyBridge)
    (inhabited : context.TypicalStateScopeInhabitedFor measure) :
    ∃ state, context.typical measure state ∧
      ∀ property, context.propertyTypicalFor measure property →
        context.hasProperty state property := by
  obtain ⟨state, selected⟩ := inhabited
  exact ⟨state, selected, fun property licensed =>
    bridge measure property licensed state selected⟩

theorem nonvacuous_typical_property_exhibits_selected_state
    (context :
      TypicalitySelectionContext TypicalState Property TypicalMeasure)
    (measure : TypicalMeasure) (property : Property)
    (nonvacuous : context.NonvacuousTypicalPropertyFor measure property) :
    ∃ state, context.typical measure state :=
  nonvacuous.2

theorem typical_state_has_typical_property_through_bridge
    (context :
      TypicalitySelectionContext TypicalState Property TypicalMeasure)
    (measure : TypicalMeasure) (state : TypicalState)
    (property : Property)
    (propertyTypical : context.propertyTypicalFor measure property)
    (typical : context.typical measure state)
    (bridge : context.TypicalPropertyBridge) :
    context.hasProperty state property :=
  bridge measure property propertyTypical state typical

namespace Countermodels

inductive TestEvent where
  | selected
  | omitted
deriving DecidableEq

inductive TestNumber where
  | low
  | high
deriving DecidableEq

inductive TestBasis where
  | scatteringModel
  | controlModel
deriving DecidableEq

inductive TestPhysicalState where
  | decayingNucleus
  | stableControl
deriving DecidableEq

inductive TestEnsemble where
  | preparedPopulation
  | controlPopulation
deriving DecidableEq

inductive TestSample where
  | detectedSample
  | controlSample
deriving DecidableEq

inductive TestRegime where
  | declared
  | excluded
deriving DecidableEq

def predictiveAssignment :
    PredictiveProbabilityContext TestBasis TestEvent TestNumber TestRegime where
  predictiveProbability := fun basis event number regime =>
    basis = .scatteringModel ∧ event = .selected ∧
      number = .high ∧ regime = .declared

def absentObjectiveChance :
    ObjectiveChanceContext
      TestPhysicalState TestEvent TestNumber TestRegime where
  objectiveChance := fun state event number regime =>
    state = .decayingNucleus ∧ event = .omitted ∧
      number = .low ∧ regime = .declared

theorem predictive_and_objective_roles_distinguish_events_and_states :
    predictiveAssignment.predictiveProbability
        .scatteringModel .selected .high .declared ∧
      absentObjectiveChance.objectiveChance
          .decayingNucleus .omitted .low .declared ∧
        ¬absentObjectiveChance.objectiveChance
          .decayingNucleus .selected .high .declared ∧
          ¬predictiveAssignment.predictiveProbability
            .controlModel .selected .high .declared := by
  simp [predictiveAssignment, absentObjectiveChance]

theorem predictive_assignment_does_not_establish_objective_chance :
    predictiveAssignment.predictiveProbability
        .scatteringModel .selected .high .declared ∧
      ¬absentObjectiveChance.objectiveChance
        .decayingNucleus .selected .high .declared := by
  simp [predictiveAssignment, absentObjectiveChance]

theorem predictive_assignment_without_physical_bridge_does_not_supply_chance :
    ¬PredictiveChanceBridgeAt
      predictiveAssignment absentObjectiveChance
        .scatteringModel .decayingNucleus .declared := by
  intro bridge
  have chance :=
    bridge .selected .high ⟨rfl, rfl, rfl, rfl⟩
  exact TestEvent.noConfusion chance.2.1

def assignedEnsembleProbability :
    EnsembleProbabilityContext
      TestEnsemble TestEvent TestNumber TestRegime where
  ensembleProbability := fun ensemble event number regime =>
    ensemble = .preparedPopulation ∧ event = .selected ∧
      number = .high ∧ regime = .declared

def absentSampleFrequency :
    EnsembleFrequencyContext TestSample TestEvent TestNumber TestRegime where
  ensembleFrequency := fun sample event number regime =>
    sample = .detectedSample ∧ event = .omitted ∧
      number = .low ∧ regime = .declared

theorem population_and_sample_roles_distinguish_assignment_from_frequency :
    assignedEnsembleProbability.ensembleProbability
        .preparedPopulation .selected .high .declared ∧
      absentSampleFrequency.ensembleFrequency
          .detectedSample .omitted .low .declared ∧
        ¬absentSampleFrequency.ensembleFrequency
          .detectedSample .selected .high .declared ∧
          ¬assignedEnsembleProbability.ensembleProbability
            .controlPopulation .selected .high .declared := by
  simp [assignedEnsembleProbability, absentSampleFrequency]

theorem ensemble_probability_does_not_establish_observed_frequency :
    assignedEnsembleProbability.ensembleProbability
        .preparedPopulation .selected .high .declared ∧
      ¬absentSampleFrequency.ensembleFrequency
        .detectedSample .selected .high .declared := by
  simp [assignedEnsembleProbability, absentSampleFrequency]

theorem ensemble_assignment_without_sample_bridge_does_not_supply_frequency :
    ¬EnsembleFrequencyBridgeAt
      assignedEnsembleProbability absentSampleFrequency
        .preparedPopulation .detectedSample .declared := by
  intro bridge
  have frequency :=
    bridge .selected .high ⟨rfl, rfl, rfl, rfl⟩
  exact TestEvent.noConfusion frequency.2.1

inductive TestState where
  | typical
  | exceptional
deriving DecidableEq

inductive TestTypicalProperty where
  | equilibriumBehavior
  | exceptionalBehavior
deriving DecidableEq

inductive TestTypicalMeasure where
  | equilibriumMeasure
  | alternateMeasure
deriving DecidableEq

def typicalSelectionButNotUniversal :
    TypicalitySelectionContext
      TestState TestTypicalProperty TestTypicalMeasure where
  typical := fun measure state =>
    measure = .equilibriumMeasure ∧ state = .typical
  hasProperty := fun state property =>
    (state = .typical ∧ property = .equilibriumBehavior) ∨
      (state = .exceptional ∧ property = .exceptionalBehavior)
  propertyTypicalFor := fun measure property =>
    measure = .equilibriumMeasure ∧
      property = .equilibriumBehavior

theorem typicality_distinguishes_measure_state_and_exceptional_property :
    typicalSelectionButNotUniversal.typical
        .equilibriumMeasure .typical ∧
      ¬typicalSelectionButNotUniversal.typical
          .equilibriumMeasure .exceptional ∧
        typicalSelectionButNotUniversal.propertyTypicalFor
            .equilibriumMeasure .equilibriumBehavior ∧
          ¬typicalSelectionButNotUniversal.propertyTypicalFor
              .equilibriumMeasure .exceptionalBehavior ∧
            typicalSelectionButNotUniversal.hasProperty
              .exceptional .exceptionalBehavior := by
  simp [typicalSelectionButNotUniversal]

theorem typical_selection_bridge :
    typicalSelectionButNotUniversal.TypicalPropertyBridge := by
  intro measure property propertyTypical state typical
  rcases propertyTypical with ⟨measureSelected, propertySelected⟩
  rcases typical with ⟨_, stateSelected⟩
  exact Or.inl ⟨stateSelected, propertySelected⟩

theorem typical_property_is_not_universal :
    ¬typicalSelectionButNotUniversal.UniversalProperty
      .equilibriumBehavior := by
  intro universal
  have exceptional := universal .exceptional
  rcases exceptional with typical | exceptional
  · exact TestState.noConfusion typical.1
  · exact TestTypicalProperty.noConfusion exceptional.2

theorem typical_property_does_not_mean_universal_property :
    typicalSelectionButNotUniversal.propertyTypicalFor
        .equilibriumMeasure .equilibriumBehavior ∧
      ¬typicalSelectionButNotUniversal.UniversalProperty
        .equilibriumBehavior :=
  ⟨⟨rfl, rfl⟩, typical_property_is_not_universal⟩

theorem selected_typical_property_has_an_actual_typical_state :
    typicalSelectionButNotUniversal.NonvacuousTypicalPropertyFor
        .equilibriumMeasure .equilibriumBehavior ∧
      typicalSelectionButNotUniversal.hasProperty
          .exceptional .exceptionalBehavior ∧
        ¬typicalSelectionButNotUniversal.UniversalProperty
          .equilibriumBehavior :=
  ⟨⟨⟨rfl, rfl⟩, ⟨.typical, ⟨rfl, rfl⟩⟩⟩,
    Or.inr ⟨rfl, rfl⟩, typical_property_is_not_universal⟩

def typicalPropertyWithoutSelectedState :
    TypicalitySelectionContext
      TestState TestTypicalProperty TestTypicalMeasure where
  typical := fun measure state =>
    measure = .alternateMeasure ∧ state = .typical
  hasProperty := fun state property =>
    (state = .typical ∧ property = .equilibriumBehavior) ∨
      (state = .exceptional ∧ property = .exceptionalBehavior)
  propertyTypicalFor := fun measure property =>
    measure = .equilibriumMeasure ∧
      property = .equilibriumBehavior

theorem declared_typical_property_without_selected_state_is_vacuous :
    typicalPropertyWithoutSelectedState.propertyTypicalFor
        .equilibriumMeasure .equilibriumBehavior ∧
      typicalPropertyWithoutSelectedState.TypicalPropertyBridge ∧
        ¬typicalPropertyWithoutSelectedState.TypicalStateScopeInhabitedFor
            .equilibriumMeasure ∧
          ¬typicalPropertyWithoutSelectedState.NonvacuousTypicalPropertyFor
            .equilibriumMeasure .equilibriumBehavior := by
  have noScope :
      ¬typicalPropertyWithoutSelectedState.TypicalStateScopeInhabitedFor
        .equilibriumMeasure := by
    rintro ⟨state, selected⟩
    exact TestTypicalMeasure.noConfusion selected.1
  refine ⟨⟨rfl, rfl⟩, ?_, noScope, ?_⟩
  · intro measure property declared state selected
    exact TestTypicalMeasure.noConfusion
      (declared.1.symm.trans selected.1)
  · intro nonvacuous
    exact noScope nonvacuous.2

end Countermodels

end PhysicsLogic.Philosophy.ProbabilityRoles
