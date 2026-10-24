import PhysicsLogic.Philosophy.ProbabilityRoles

/-!
# Deprecated Probability-Role Bridges

The active probability-role module retains the separately typed predictive,
objective-chance, ensemble-probability, empirical-frequency, and typicality
vocabularies that primary papers actually use. The transfer laws below and the
combined chance/credence/frequency registry had no theorem-level paper client.
Jaynes 1957 formerly populated the registry only to project its paper-local
epistemic probability straight back out. These declarations are preserved
until independent primary papers require the same bridges.
-/

set_option autoImplicit false

namespace PhysicsLogic.Philosophy.ProbabilityRoles

universe uBasis uState uInformation uEvent uNumber uEnsemble uSample uRegime

variable
  {Basis : Type uBasis} {State : Type uState}
  {Event : Type uEvent} {Number : Type uNumber}
  {Population : Type uEnsemble} {Sample : Type uSample}
  {Regime : Type uRegime}

def PredictiveProbabilityContext.TracksObjectiveChance
    (prediction : PredictiveProbabilityContext Basis Event Number Regime)
    (chance : ObjectiveChanceContext State Event Number Regime)
    (basisRepresents : Basis -> State -> Regime -> Prop) : Prop :=
  forall basis state event number regime,
    basisRepresents basis state regime ->
      chance.objectiveChance state event number regime ->
        prediction.predictiveProbability basis event number regime

theorem objective_chance_becomes_predictive_only_through_representation_bridge
    (prediction : PredictiveProbabilityContext Basis Event Number Regime)
    (chance : ObjectiveChanceContext State Event Number Regime)
    (basisRepresents : Basis -> State -> Regime -> Prop)
    (basis : Basis) (state : State) (event : Event)
    (number : Number) (regime : Regime)
    (represents : basisRepresents basis state regime)
    (objective : chance.objectiveChance state event number regime)
    (bridge : prediction.TracksObjectiveChance chance basisRepresents) :
    prediction.predictiveProbability basis event number regime :=
  bridge basis state event number regime represents objective

def EnsembleFrequencyContext.TracksEnsembleProbability
    (frequency : EnsembleFrequencyContext Sample Event Number Regime)
    (probability : EnsembleProbabilityContext Population Event Number Regime)
    (sampledFrom : Sample -> Population -> Regime -> Prop) : Prop :=
  forall sample population event number regime,
    sampledFrom sample population regime ->
      probability.ensembleProbability population event number regime ->
        frequency.ensembleFrequency sample event number regime

theorem ensemble_probability_becomes_empirical_frequency_only_through_sampling_bridge
    (frequency : EnsembleFrequencyContext Sample Event Number Regime)
    (probability : EnsembleProbabilityContext Population Event Number Regime)
    (sampledFrom : Sample -> Population -> Regime -> Prop)
    (sample : Sample) (population : Population) (event : Event)
    (number : Number) (regime : Regime)
    (sampling : sampledFrom sample population regime)
    (assigned : probability.ensembleProbability population event number regime)
    (bridge : frequency.TracksEnsembleProbability probability sampledFrom) :
    frequency.ensembleFrequency sample event number regime :=
  bridge sample population event number regime sampling assigned

structure ProbabilityRoleContext
    (State : Type uState) (Information : Type uInformation)
    (Event : Type uEvent) (Number : Type uNumber)
    (Ensemble : Type uEnsemble) (Regime : Type uRegime) where
  objectiveChance : State -> Event -> Number -> Regime -> Prop
  epistemicProbability : Information -> Event -> Number -> Regime -> Prop
  ensembleFrequency : Ensemble -> Event -> Number -> Regime -> Prop
  admissibleInformation : Information -> State -> Regime -> Prop

variable
  {Information : Type uInformation} {Ensemble : Type uEnsemble}

def ProbabilityRoleContext.CredenceTracksChance
    (context :
      ProbabilityRoleContext State Information Event Number Ensemble Regime) :
    Prop :=
  forall state information event number regime,
    context.admissibleInformation information state regime ->
      context.objectiveChance state event number regime ->
        context.epistemicProbability information event number regime

def ProbabilityRoleContext.FrequencyTracksChance
    (context :
      ProbabilityRoleContext State Information Event Number Ensemble Regime)
    (ensembleRepresents : Ensemble -> State -> Regime -> Prop) : Prop :=
  forall ensemble state event number regime,
    ensembleRepresents ensemble state regime ->
      context.objectiveChance state event number regime ->
        context.ensembleFrequency ensemble event number regime

def ProbabilityRoleContext.toObjectiveChanceContext
    (context :
      ProbabilityRoleContext State Information Event Number Ensemble Regime) :
    ObjectiveChanceContext State Event Number Regime where
  objectiveChance := context.objectiveChance

def ProbabilityRoleContext.toEnsembleFrequencyContext
    (context :
      ProbabilityRoleContext State Information Event Number Ensemble Regime) :
    EnsembleFrequencyContext Ensemble Event Number Regime where
  ensembleFrequency := context.ensembleFrequency

theorem admissible_credence_follows_chance_only_through_bridge
    (context :
      ProbabilityRoleContext State Information Event Number Ensemble Regime)
    (state : State) (information : Information)
    (event : Event) (number : Number) (regime : Regime)
    (admissible : context.admissibleInformation information state regime)
    (chance : context.objectiveChance state event number regime)
    (bridge : context.CredenceTracksChance) :
    context.epistemicProbability information event number regime :=
  bridge state information event number regime admissible chance

namespace Countermodels

def locallyAgreeingRoles :
    ProbabilityRoleContext Unit Unit TestEvent TestNumber Unit Unit where
  objectiveChance := fun _ event number _ =>
    (event = .selected ∧ number = .high) ∨
      (event = .omitted ∧ number = .high)
  epistemicProbability := fun _ event number _ =>
    (event = .selected ∧ number = .high) ∨
      (event = .omitted ∧ number = .low)
  ensembleFrequency := fun _ event number _ =>
    event = .selected ∧ number = .high
  admissibleInformation := fun _ _ _ => True

theorem roles_numerically_agree_for_selected_event :
    locallyAgreeingRoles.objectiveChance () .selected .high () ∧
      locallyAgreeingRoles.epistemicProbability () .selected .high () ∧
      locallyAgreeingRoles.ensembleFrequency () .selected .high () :=
  ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

theorem credence_does_not_globally_track_chance :
    ¬locallyAgreeingRoles.CredenceTracksChance := by
  intro tracks
  have omittedHigh :=
    tracks () () .omitted .high () trivial (Or.inr ⟨rfl, rfl⟩)
  rcases omittedHigh with selectedCase | omittedCase
  · cases selectedCase.1
  · cases omittedCase.2

theorem numerical_agreement_does_not_identify_probability_roles :
    locallyAgreeingRoles.objectiveChance () .selected .high () ∧
      locallyAgreeingRoles.epistemicProbability () .selected .high () ∧
      locallyAgreeingRoles.ensembleFrequency () .selected .high () ∧
      (∃ event number,
        locallyAgreeingRoles.epistemicProbability () event number () ∧
          ¬locallyAgreeingRoles.objectiveChance () event number ()) := by
  refine ⟨Or.inl ⟨rfl, rfl⟩, Or.inl ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
    .omitted, .low, Or.inr ⟨rfl, rfl⟩, ?_⟩
  intro chance
  rcases chance with selectedCase | omittedCase
  · cases selectedCase.1
  · cases omittedCase.2

end Countermodels

end PhysicsLogic.Philosophy.ProbabilityRoles
