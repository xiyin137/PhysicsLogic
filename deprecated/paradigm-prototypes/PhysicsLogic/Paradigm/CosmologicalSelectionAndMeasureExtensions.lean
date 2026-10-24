import PhysicsLogic.Philosophy.Evidence
import PhysicsLogic.Philosophy.ProbabilityRoles

/-!
# Deprecated Cosmological Selection and Measure Extensions

This executable snapshot contains the former observer-selection and
measure/clock robustness interfaces. Weinberg 1987 was their only selection
client, while Linde-Linde-Mezhlumian 1993 only projected its paper-local
stationarity relation through the measure context and did not realize the
generic invariance propositions. These contracts remain outside the active
package until independent papers establish the same logical patterns.

The independently repeated cosmic-variance core remains active in
`PhysicsLogic.Paradigm.CosmologicalInference`.

# Historical Cosmological Observation and Inference

Cosmological inference often relates an ensemble prediction to one realized
sky, conditions a prior possibility space on observer compatibility, and
chooses a measure on a self-reproducing spacetime. These are distinct logical
operations.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.CosmologicalInference

universe
  uModel uRealization uObservable uEstimate
  uWorld uParameter uCondition
  uMeasure uEvent uClock uDistribution

structure CosmicVarianceContext
    (Model : Type uModel) (Realization : Type uRealization)
    (Observable : Type uObservable) (Estimate : Type uEstimate) where
  possibleUnder : Realization → Model → Prop
  observableIn : Observable → Realization → Prop
  estimateFrom : Realization → Observable → Estimate
  ensembleTarget : Model → Observable → Estimate
  accessible : Realization → Prop
  measurementNoiseFree : Realization → Observable → Prop
  independentReplica : Realization → Realization → Prop

variable
  {Model : Type uModel} {Realization : Type uRealization}
  {Observable : Type uObservable} {Estimate : Type uEstimate}

def CosmicVarianceContext.SamplingVariationAt
    (context :
      CosmicVarianceContext Model Realization Observable Estimate)
    (model : Model) (observable : Observable) : Prop :=
  ∃ first second,
    context.possibleUnder first model ∧
      context.possibleUnder second model ∧
        context.observableIn observable first ∧
          context.observableIn observable second ∧
            context.estimateFrom first observable ≠
              context.estimateFrom second observable

def CosmicVarianceContext.RecoversEnsembleTargetFromEveryRealization
    (context :
      CosmicVarianceContext Model Realization Observable Estimate)
    (model : Model) (observable : Observable) : Prop :=
  ∀ realization,
    context.possibleUnder realization model →
      context.observableIn observable realization →
        context.estimateFrom realization observable =
          context.ensembleTarget model observable

def CosmicVarianceContext.IndependentReplicationAvailable
    (context :
      CosmicVarianceContext Model Realization Observable Estimate)
    (model : Model) : Prop :=
  ∃ first second,
    context.accessible first ∧
      context.accessible second ∧
        context.possibleUnder first model ∧
          context.possibleUnder second model ∧
            first ≠ second ∧
              context.independentReplica first second

theorem sampling_variation_excludes_exact_recovery_from_every_realization
    (context :
      CosmicVarianceContext Model Realization Observable Estimate)
    (model : Model) (observable : Observable)
    (variation : context.SamplingVariationAt model observable) :
    ¬context.RecoversEnsembleTargetFromEveryRealization
      model observable := by
  intro recovery
  obtain
    ⟨first, second, firstPossible, secondPossible,
      firstIn, secondIn, different⟩ := variation
  exact different
    ((recovery first firstPossible firstIn).trans
      (recovery second secondPossible secondIn).symm)

structure SelectionConditioningContext
    (World : Type uWorld) (Parameter : Type uParameter)
    (Condition : Type uCondition) where
  priorAdmissible : World → Prop
  observerCompatible : World → Condition → Prop
  conditionedAdmissible : Condition → World → Prop
  parameterValue : World → Parameter
  allowedBySelection : Condition → Parameter → Prop

variable
  {World : Type uWorld} {Parameter : Type uParameter}
  {Condition : Type uCondition}

def SelectionConditioningContext.CorrectlyConditioned
    (context :
      SelectionConditioningContext World Parameter Condition)
    (condition : Condition) : Prop :=
  ∀ world,
    context.conditionedAdmissible condition world ↔
      context.priorAdmissible world ∧
        context.observerCompatible world condition

def SelectionConditioningContext.SelectionBoundSound
    (context :
      SelectionConditioningContext World Parameter Condition)
    (condition : Condition) : Prop :=
  ∀ world,
    context.priorAdmissible world →
      context.observerCompatible world condition →
        context.allowedBySelection
          condition (context.parameterValue world)

def SelectionConditioningContext.ConditionedWorldExists
    (context :
      SelectionConditioningContext World Parameter Condition)
    (condition : Condition) : Prop :=
  ∃ world, context.conditionedAdmissible condition world

def SelectionConditioningContext.ConditionedParameterAgreement
    (context :
      SelectionConditioningContext World Parameter Condition)
    (condition : Condition) : Prop :=
  ∀ first second,
    context.conditionedAdmissible condition first →
      context.conditionedAdmissible condition second →
        context.parameterValue first = context.parameterValue second

def SelectionConditioningContext.SelectionIdentifiesParameter
    (context :
      SelectionConditioningContext World Parameter Condition)
    (condition : Condition) : Prop :=
  context.ConditionedWorldExists condition ∧
    context.ConditionedParameterAgreement condition

theorem selection_identification_exposes_realized_parameter
    (context :
      SelectionConditioningContext World Parameter Condition)
    (condition : Condition)
    (identified : context.SelectionIdentifiesParameter condition) :
    ∃ world parameter,
      context.conditionedAdmissible condition world ∧
        context.parameterValue world = parameter ∧
          ∀ candidate,
            context.conditionedAdmissible condition candidate →
              context.parameterValue candidate = parameter := by
  obtain ⟨world, conditioned⟩ := identified.1
  exact
    ⟨world, context.parameterValue world, conditioned, rfl,
      fun candidate candidateConditioned =>
        identified.2 candidate world candidateConditioned conditioned⟩

theorem conditioned_observation_respects_prior_and_selection_bound
    (context :
      SelectionConditioningContext World Parameter Condition)
    (condition : Condition) (world : World)
    (conditioned : context.conditionedAdmissible condition world)
    (correct : context.CorrectlyConditioned condition)
    (bound : context.SelectionBoundSound condition) :
    context.priorAdmissible world ∧
      context.observerCompatible world condition ∧
        context.allowedBySelection
          condition (context.parameterValue world) := by
  have requirements := (correct world).1 conditioned
  exact
    ⟨requirements.1, requirements.2,
      bound world requirements.1 requirements.2⟩

structure CosmologicalMeasureContext
    (Measure : Type uMeasure) (Event : Type uEvent)
    (Clock : Type uClock) (Distribution : Type uDistribution) where
  admissibleMeasure : Measure → Prop
  admissibleClock : Clock → Prop
  atLeastAsLikely : Measure → Event → Event → Prop
  stationaryUnder : Measure → Clock → Distribution → Prop

variable
  {Measure : Type uMeasure} {Event : Type uEvent}
  {Clock : Type uClock} {Distribution : Type uDistribution}

/-- Agreement of a comparison across admissible measures; possibly vacuous. -/
def CosmologicalMeasureContext.ComparisonAgreementLaw
    (context :
      CosmologicalMeasureContext Measure Event Clock Distribution)
    (left right : Event) : Prop :=
  ∀ firstMeasure secondMeasure,
    context.admissibleMeasure firstMeasure →
      context.admissibleMeasure secondMeasure →
        (context.atLeastAsLikely firstMeasure left right ↔
          context.atLeastAsLikely secondMeasure left right)

/--
The selected ranking holds and is robust across at least two distinct
admissible measures.
-/
def CosmologicalMeasureContext.ComparisonMeasureRobust
    (context :
      CosmologicalMeasureContext Measure Event Clock Distribution)
    (left right : Event) : Prop :=
  ∃ firstMeasure secondMeasure,
    firstMeasure ≠ secondMeasure ∧
      context.admissibleMeasure firstMeasure ∧
        context.admissibleMeasure secondMeasure ∧
          context.atLeastAsLikely firstMeasure left right ∧
            context.ComparisonAgreementLaw left right

def CosmologicalMeasureContext.ComparisonMeasureSensitive
    (context :
      CosmologicalMeasureContext Measure Event Clock Distribution)
    (left right : Event) : Prop :=
  ∃ firstMeasure secondMeasure,
    context.admissibleMeasure firstMeasure ∧
      context.admissibleMeasure secondMeasure ∧
        context.atLeastAsLikely firstMeasure left right ∧
          ¬context.atLeastAsLikely secondMeasure left right

/-- Agreement of stationarity status across clocks; possibly vacuous. -/
def CosmologicalMeasureContext.StationarityAgreementLaw
    (context :
      CosmologicalMeasureContext Measure Event Clock Distribution)
    (measure : Measure) (distribution : Distribution) : Prop :=
  ∀ firstClock secondClock,
    context.admissibleClock firstClock →
      context.admissibleClock secondClock →
        (context.stationaryUnder measure firstClock distribution ↔
          context.stationaryUnder measure secondClock distribution)

/--
One stationary distribution has invariant status across at least two distinct
admissible clocks.
-/
def CosmologicalMeasureContext.StationarityClockInvariant
    (context :
      CosmologicalMeasureContext Measure Event Clock Distribution)
    (measure : Measure) (distribution : Distribution) : Prop :=
  ∃ firstClock secondClock,
    firstClock ≠ secondClock ∧
      context.admissibleClock firstClock ∧
        context.admissibleClock secondClock ∧
          context.stationaryUnder measure firstClock distribution ∧
            context.StationarityAgreementLaw measure distribution

theorem robust_comparison_holds_under_every_admissible_measure
    (context :
      CosmologicalMeasureContext Measure Event Clock Distribution)
    (left right : Event)
    (robust : context.ComparisonMeasureRobust left right)
    (measure : Measure)
    (admissible : context.admissibleMeasure measure) :
    context.atLeastAsLikely measure left right := by
  obtain
    ⟨firstMeasure, _secondMeasure, _distinct, firstAdmissible,
      _secondAdmissible, firstRanking, agreement⟩ := robust
  exact
    (agreement firstMeasure measure firstAdmissible admissible).1
      firstRanking

theorem invariant_stationarity_holds_under_every_admissible_clock
    (context :
      CosmologicalMeasureContext Measure Event Clock Distribution)
    (measure : Measure) (distribution : Distribution)
    (invariant : context.StationarityClockInvariant measure distribution)
    (clock : Clock)
    (admissible : context.admissibleClock clock) :
    context.stationaryUnder measure clock distribution := by
  obtain
    ⟨firstClock, _secondClock, _distinct, firstAdmissible,
      _secondAdmissible, stationary, agreement⟩ := invariant
  exact
    (agreement firstClock clock firstAdmissible admissible).1 stationary

theorem measure_sensitive_comparison_excludes_measure_robust_prediction
    (context :
      CosmologicalMeasureContext Measure Event Clock Distribution)
    (left right : Event)
    (sensitive : context.ComparisonMeasureSensitive left right) :
    ¬context.ComparisonMeasureRobust left right := by
  intro robust
  obtain
    ⟨firstMeasure, secondMeasure, firstAdmissible,
      secondAdmissible, firstRanking, secondNotRanking⟩ := sensitive
  exact secondNotRanking
    (robust_comparison_holds_under_every_admissible_measure
      context left right robust secondMeasure secondAdmissible)

theorem clock_dependent_stationarity_excludes_invariant_stationarity
    (context :
      CosmologicalMeasureContext Measure Event Clock Distribution)
    (measure : Measure) (distribution : Distribution)
    (firstClock secondClock : Clock)
    (_firstAdmissible : context.admissibleClock firstClock)
    (secondAdmissible : context.admissibleClock secondClock)
    (_stationary : context.stationaryUnder measure firstClock distribution)
    (notStationary :
      ¬context.stationaryUnder measure secondClock distribution) :
    ¬context.StationarityClockInvariant measure distribution := by
  intro invariant
  exact notStationary
    (invariant_stationarity_holds_under_every_admissible_clock
      context measure distribution invariant secondClock secondAdmissible)

namespace Countermodels

inductive SkyRealization where
  | low
  | high
deriving DecidableEq

def noiseFreeSingleSky :
    CosmicVarianceContext Unit SkyRealization Unit Bool where
  possibleUnder := fun _ _ => True
  observableIn := fun _ _ => True
  estimateFrom
    | .low, _ => false
    | .high, _ => true
  ensembleTarget := fun _ _ => false
  accessible
    | .low => True
    | .high => False
  measurementNoiseFree := fun _ _ => True
  independentReplica := fun _ _ => False

theorem sky_has_sampling_variation :
    noiseFreeSingleSky.SamplingVariationAt () () := by
  exact
    ⟨.low, .high, trivial, trivial, trivial, trivial,
      Bool.false_ne_true⟩

theorem noise_free_single_sky_retains_cosmic_variance :
    noiseFreeSingleSky.measurementNoiseFree .low () ∧
      noiseFreeSingleSky.SamplingVariationAt () () ∧
      ¬noiseFreeSingleSky.RecoversEnsembleTargetFromEveryRealization
        () () ∧
      ¬noiseFreeSingleSky.IndependentReplicationAvailable () := by
  refine
    ⟨trivial, sky_has_sampling_variation,
      sampling_variation_excludes_exact_recovery_from_every_realization
        noiseFreeSingleSky () () sky_has_sampling_variation,
      ?_⟩
  intro replication
  obtain
    ⟨first, second, firstAccessible, secondAccessible,
      firstPossible, secondPossible, distinct, independent⟩ := replication
  exact independent

inductive SelectionWorld where
  | low
  | high
deriving DecidableEq

def nonidentifyingObserverSelection :
    SelectionConditioningContext SelectionWorld Bool Unit where
  priorAdmissible := fun _ => True
  observerCompatible := fun _ _ => True
  conditionedAdmissible := fun _ _ => True
  parameterValue
    | .low => false
    | .high => true
  allowedBySelection := fun _ _ => True

theorem observer_selection_is_correctly_conditioned :
    nonidentifyingObserverSelection.CorrectlyConditioned () := by
  intro world
  simp [nonidentifyingObserverSelection]

theorem observer_selection_bound_does_not_identify_parameter :
    nonidentifyingObserverSelection.CorrectlyConditioned () ∧
      nonidentifyingObserverSelection.SelectionBoundSound () ∧
      ¬nonidentifyingObserverSelection.SelectionIdentifiesParameter () := by
  refine
    ⟨observer_selection_is_correctly_conditioned,
      by intro world prior compatible; trivial, ?_⟩
  intro identifies
  exact Bool.false_ne_true (identifies.2 .low .high trivial trivial)

def emptyObserverSelection :
    SelectionConditioningContext Unit Unit Unit where
  priorAdmissible := fun _ => False
  observerCompatible := fun _ _ => True
  conditionedAdmissible := fun _ _ => False
  parameterValue := fun _ => ()
  allowedBySelection := fun _ _ => True

theorem empty_conditioning_agreement_does_not_identify_parameter :
    emptyObserverSelection.CorrectlyConditioned () ∧
      emptyObserverSelection.SelectionBoundSound () ∧
        emptyObserverSelection.ConditionedParameterAgreement () ∧
          ¬emptyObserverSelection.SelectionIdentifiesParameter () := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro world
    simp [emptyObserverSelection]
  · intro world prior
    exact False.elim prior
  · intro first second firstConditioned
    exact False.elim firstConditioned
  · intro identified
    obtain ⟨world, conditioned⟩ := identified.1
    exact conditioned

def identifiedObserverSelection :
    SelectionConditioningContext Unit Bool Unit where
  priorAdmissible := fun _ => True
  observerCompatible := fun _ _ => True
  conditionedAdmissible := fun _ _ => True
  parameterValue := fun _ => false
  allowedBySelection := fun _ value => value = false

theorem inhabited_single_value_conditioning_identifies_realized_parameter :
    identifiedObserverSelection.CorrectlyConditioned () ∧
      identifiedObserverSelection.SelectionBoundSound () ∧
        identifiedObserverSelection.SelectionIdentifiesParameter () := by
  refine ⟨?_, ?_, ?_⟩
  · intro world
    simp [identifiedObserverSelection]
  · intro world prior compatible
    rfl
  · exact
      ⟨⟨(), trivial⟩,
        fun first second firstConditioned secondConditioned => rfl⟩

inductive TestMeasure where
  | comoving
  | volumeWeighted
deriving DecidableEq

inductive TestEvent where
  | first
  | second
deriving DecidableEq

inductive TestClock where
  | properTime
  | scaleFactor
deriving DecidableEq

def measureAndClockSensitive :
    CosmologicalMeasureContext
      TestMeasure TestEvent TestClock Unit where
  admissibleMeasure := fun _ => True
  admissibleClock := fun _ => True
  atLeastAsLikely
    | .comoving, .first, .second => True
    | .volumeWeighted, .first, .second => False
    | _, left, right => left = right
  stationaryUnder := fun _ clock _ => clock = .properTime

theorem cosmological_ranking_depends_on_measure :
    measureAndClockSensitive.ComparisonMeasureSensitive
      .first .second := by
  exact
    ⟨.comoving, .volumeWeighted, trivial, trivial, trivial, id⟩

theorem admissible_measure_choice_can_change_prediction :
    ¬measureAndClockSensitive.ComparisonMeasureRobust
      .first .second :=
  measure_sensitive_comparison_excludes_measure_robust_prediction
    measureAndClockSensitive .first .second
      cosmological_ranking_depends_on_measure

theorem stationarity_under_one_clock_need_not_be_clock_invariant :
    measureAndClockSensitive.stationaryUnder
        .volumeWeighted .properTime () ∧
      ¬measureAndClockSensitive.StationarityClockInvariant
        .volumeWeighted () := by
  constructor
  · rfl
  · exact
      clock_dependent_stationarity_excludes_invariant_stationarity
        measureAndClockSensitive .volumeWeighted ()
          .properTime .scaleFactor trivial trivial rfl
          (by intro equality; cases equality)

def emptyMeasureAndClockScope :
    CosmologicalMeasureContext Unit Unit Unit Unit where
  admissibleMeasure := fun _ => False
  admissibleClock := fun _ => False
  atLeastAsLikely := fun _ _ _ => True
  stationaryUnder := fun _ _ _ => True

theorem empty_measure_agreement_law_is_not_robust_comparison :
    emptyMeasureAndClockScope.ComparisonAgreementLaw () () ∧
      ¬emptyMeasureAndClockScope.ComparisonMeasureRobust () () := by
  constructor
  · intro firstMeasure secondMeasure firstAdmissible
    exact False.elim firstAdmissible
  · intro robust
    obtain
      ⟨firstMeasure, secondMeasure, distinct, firstAdmissible,
        secondAdmissible, ranking, agreement⟩ := robust
    exact firstAdmissible

theorem empty_clock_agreement_law_is_not_invariant_stationarity :
    emptyMeasureAndClockScope.StationarityAgreementLaw () () ∧
      ¬emptyMeasureAndClockScope.StationarityClockInvariant () () := by
  constructor
  · intro firstClock secondClock firstAdmissible
    exact False.elim firstAdmissible
  · intro invariant
    obtain
      ⟨firstClock, secondClock, distinct, firstAdmissible,
        secondAdmissible, stationary, agreement⟩ := invariant
    exact firstAdmissible

def singletonMeasureAndClockScope :
    CosmologicalMeasureContext Unit Unit Unit Unit where
  admissibleMeasure := fun _ => True
  admissibleClock := fun _ => True
  atLeastAsLikely := fun _ _ _ => True
  stationaryUnder := fun _ _ _ => True

def robustMeasureAndClockScope :
    CosmologicalMeasureContext
      TestMeasure Unit TestClock Unit where
  admissibleMeasure := fun _ => True
  admissibleClock := fun _ => True
  atLeastAsLikely := fun _ _ _ => True
  stationaryUnder := fun _ _ _ => True

theorem two_measure_ranking_is_robust :
    robustMeasureAndClockScope.ComparisonMeasureRobust () () := by
  refine
    ⟨.comoving, .volumeWeighted, ?_, trivial, trivial, trivial, ?_⟩
  · intro equality
    cases equality
  · intro firstMeasure secondMeasure firstAdmissible secondAdmissible
    exact Iff.rfl

theorem two_clock_stationarity_is_invariant :
    robustMeasureAndClockScope.StationarityClockInvariant .comoving () := by
  refine
    ⟨.properTime, .scaleFactor, ?_, trivial, trivial, trivial, ?_⟩
  · intro equality
    cases equality
  · intro firstClock secondClock firstAdmissible secondAdmissible
    exact Iff.rfl

theorem singleton_measure_agreement_law_is_not_robust_comparison :
    singletonMeasureAndClockScope.ComparisonAgreementLaw () () ∧
      ¬singletonMeasureAndClockScope.ComparisonMeasureRobust () () := by
  constructor
  · intro firstMeasure secondMeasure firstAdmissible secondAdmissible
    exact Iff.rfl
  · intro robust
    obtain
      ⟨firstMeasure, secondMeasure, distinct, firstAdmissible,
        secondAdmissible, ranking, agreement⟩ := robust
    exact distinct (Subsingleton.elim firstMeasure secondMeasure)

theorem singleton_clock_agreement_law_is_not_invariant_stationarity :
    singletonMeasureAndClockScope.StationarityAgreementLaw () () ∧
      ¬singletonMeasureAndClockScope.StationarityClockInvariant () () := by
  constructor
  · intro firstClock secondClock firstAdmissible secondAdmissible
    exact Iff.rfl
  · intro invariant
    obtain
      ⟨firstClock, secondClock, distinct, firstAdmissible,
        secondAdmissible, stationary, agreement⟩ := invariant
    exact distinct (Subsingleton.elim firstClock secondClock)

end Countermodels

end PhysicsLogic.Paradigm.CosmologicalInference
