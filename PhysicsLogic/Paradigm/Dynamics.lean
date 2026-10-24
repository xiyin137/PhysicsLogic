/-!
# Dynamics, Determinism, and Predictive Access

Determinism is a uniqueness property of a transition relation.  Predictive
access is a distinct epistemic relation.  Individual-history and ensemble
dynamics are also kept at explicitly different state-description levels.
-/

set_option autoImplicit false

namespace PhysicsLogic.Paradigm.Dynamics

universe u v

structure Dynamics (State : Type u) (Time : Type v) where
  evolves : Time → State → State → Prop

def Dynamics.ForwardDeterministic
    {State : Type u} {Time : Type v}
    (dynamics : Dynamics State Time) : Prop :=
  ∀ time initial first second,
    dynamics.evolves time initial first →
      dynamics.evolves time initial second →
        first = second

/--
Forward uniqueness restricted to one selected initial state and time. This is
the appropriate contract when a physical argument does not assert global
forward uniqueness over every state represented by the carrier type.
-/
def Dynamics.ForwardDeterministicAt
    {State : Type u} {Time : Type v}
    (dynamics : Dynamics State Time) (time : Time) (initial : State) : Prop :=
  ∀ first second,
    dynamics.evolves time initial first →
      dynamics.evolves time initial second →
        first = second

theorem forward_determinism_is_forward_determinism_at
    {State : Type u} {Time : Type v}
    (dynamics : Dynamics State Time)
    (deterministic : dynamics.ForwardDeterministic)
    (time : Time) (initial : State) :
    dynamics.ForwardDeterministicAt time initial :=
  deterministic time initial

/-- At least one forward continuation exists for the selected time and state. -/
def Dynamics.HasForwardEvolutionAt
    {State : Type u} {Time : Type v}
    (dynamics : Dynamics State Time) (time : Time) (initial : State) : Prop :=
  ∃ final, dynamics.evolves time initial final

/--
One forward continuation exists and every continuation from the same selected
state and time is that continuation.  This is nonvacuous, unlike uniqueness
alone.
-/
def Dynamics.UniqueForwardEvolutionAt
    {State : Type u} {Time : Type v}
    (dynamics : Dynamics State Time) (time : Time) (initial : State) : Prop :=
  ∃ final,
    dynamics.evolves time initial final ∧
      ∀ candidate,
        dynamics.evolves time initial candidate → candidate = final

def Dynamics.ForwardTotal
    {State : Type u} {Time : Type v}
    (dynamics : Dynamics State Time) : Prop :=
  ∀ time initial, dynamics.HasForwardEvolutionAt time initial

/--
Existence and uniqueness for every selected time and initial state. No
topology, continuous dependence, error bound, or effective solver is asserted.
-/
def Dynamics.TotalDeterministicEvolution
    {State : Type u} {Time : Type v}
    (dynamics : Dynamics State Time) : Prop :=
  dynamics.ForwardTotal ∧ dynamics.ForwardDeterministic

/-- Legacy name for existence and uniqueness only, not stability of the solution map. -/
@[deprecated Dynamics.TotalDeterministicEvolution (since := "2026-09-05")]
abbrev Dynamics.WellPosedForwardEvolution
    {State : Type u} {Time : Type v}
    (dynamics : Dynamics State Time) : Prop :=
  dynamics.TotalDeterministicEvolution

theorem forward_existence_and_determinism_at_establish_unique_evolution_at
    {State : Type u} {Time : Type v}
    (dynamics : Dynamics State Time) (time : Time) (initial : State)
    (existence : dynamics.HasForwardEvolutionAt time initial)
    (deterministic : dynamics.ForwardDeterministicAt time initial) :
    dynamics.UniqueForwardEvolutionAt time initial := by
  rcases existence with ⟨final, evolution⟩
  exact
    ⟨final, evolution, fun candidate candidateEvolution =>
      deterministic candidate final candidateEvolution evolution⟩

theorem forward_existence_and_determinism_establish_unique_evolution_at
    {State : Type u} {Time : Type v}
    (dynamics : Dynamics State Time) (time : Time) (initial : State)
    (existence : dynamics.HasForwardEvolutionAt time initial)
    (deterministic : dynamics.ForwardDeterministic) :
    dynamics.UniqueForwardEvolutionAt time initial := by
  exact
    forward_existence_and_determinism_at_establish_unique_evolution_at
      dynamics time initial existence
        (forward_determinism_is_forward_determinism_at
          dynamics deterministic time initial)

theorem total_deterministic_evolution_is_unique_everywhere
    {State : Type u} {Time : Type v}
    (dynamics : Dynamics State Time)
    (totalDeterministic : dynamics.TotalDeterministicEvolution) :
    ∀ time initial, dynamics.UniqueForwardEvolutionAt time initial := by
  intro time initial
  exact
    forward_existence_and_determinism_establish_unique_evolution_at
      dynamics time initial (totalDeterministic.1 time initial) totalDeterministic.2

/-- Exact readback of the global existence-and-uniqueness contract. -/
theorem total_deterministic_evolution_iff_unique_successors
    {State : Type u} {Time : Type v}
    (dynamics : Dynamics State Time) :
    dynamics.TotalDeterministicEvolution ↔
      ∀ time initial, ∃ final, dynamics.evolves time initial final ∧
        ∀ candidate, dynamics.evolves time initial candidate → candidate = final := by
  constructor
  · exact total_deterministic_evolution_is_unique_everywhere dynamics
  · intro unique
    constructor
    · intro time initial
      obtain ⟨final, evolution, _⟩ := unique time initial
      exact ⟨final, evolution⟩
    · intro time initial first second firstEvolution secondEvolution
      obtain ⟨_final, _evolution, only⟩ := unique time initial
      exact (only first firstEvolution).trans (only second secondEvolution).symm

/-- Compatibility for the earlier name; this never asserted continuous dependence. -/
@[deprecated total_deterministic_evolution_is_unique_everywhere (since := "2026-09-05")]
theorem well_posed_forward_evolution_is_unique_everywhere
    {State : Type u} {Time : Type v}
    (dynamics : Dynamics State Time)
    (totalDeterministic : dynamics.TotalDeterministicEvolution) :
    ∀ time initial, dynamics.UniqueForwardEvolutionAt time initial :=
  total_deterministic_evolution_is_unique_everywhere dynamics totalDeterministic

def Dynamics.ForwardBranchingAt
    {State : Type u} {Time : Type v}
    (dynamics : Dynamics State Time) (time : Time) (initial : State) : Prop :=
  ∃ first second,
    dynamics.evolves time initial first ∧
      dynamics.evolves time initial second ∧
        first ≠ second

theorem forward_determinism_excludes_forward_branching
    {State : Type u} {Time : Type v}
    (dynamics : Dynamics State Time)
    (deterministic : dynamics.ForwardDeterministic)
    (time : Time) (initial : State) :
    ¬dynamics.ForwardBranchingAt time initial := by
  intro branching
  obtain ⟨first, second, firstEvolution, secondEvolution, distinct⟩ :=
    branching
  exact distinct
    (deterministic time initial first second
      firstEvolution secondEvolution)

theorem unique_forward_evolution_excludes_branching_at
    {State : Type u} {Time : Type v}
    (dynamics : Dynamics State Time) (time : Time) (initial : State)
    (unique : dynamics.UniqueForwardEvolutionAt time initial) :
    ¬dynamics.ForwardBranchingAt time initial := by
  intro branching
  rcases unique with ⟨final, _evolution, everyCandidate⟩
  rcases branching with
    ⟨first, second, firstEvolution, secondEvolution, distinct⟩
  exact distinct
    ((everyCandidate first firstEvolution).trans
      (everyCandidate second secondEvolution).symm)

/--
Practical prediction is represented separately from lawlike evolution.  The
relation may encode an agent, computational resource, information state, or
experimental limitation in a later adapter.
-/
structure PredictiveAccess
    (State : Type u) (Time : Type v)
    extends Dynamics State Time where
  successorPredictable : Time → State → Prop

def PredictiveAccess.UniqueButUnpredictableAt
    {State : Type u} {Time : Type v}
    (situation : PredictiveAccess State Time)
    (time : Time) (initial : State) : Prop :=
  situation.toDynamics.UniqueForwardEvolutionAt time initial ∧
    ¬situation.successorPredictable time initial

theorem unique_but_unpredictable_retains_forward_evolution
    {State : Type u} {Time : Type v}
    (situation : PredictiveAccess State Time)
    (time : Time) (initial : State)
    (result : situation.UniqueButUnpredictableAt time initial) :
    situation.toDynamics.HasForwardEvolutionAt time initial := by
  rcases result.1 with ⟨final, evolution, _unique⟩
  exact ⟨final, evolution⟩

/-!
## Uniform forecasts from incomplete information

Lorenz 1963, p. 133, considers observationally indistinguishable initial
states; Miller 1964, pp. 255-256, considers uncertain computed phase points.
A forecast must work for every evolution compatible with the same supplied
information, not merely for one nominal trajectory. This is an information-
limited accuracy criterion, not a claim about algorithms, resources, or the
probability of a forecasting error. Existence of a compatible evolution is
required separately from the universal accuracy condition.
-/

namespace FiniteInformation

universe w
variable {State : Type u} {Time : Type v} {Information : Type w}

def PossibleOutcomeAt (dynamics : Dynamics State Time)
    (compatible : Information → State → Prop) (information : Information)
    (time : Time) (final : State) : Prop :=
  ∃ initial, compatible information initial ∧ dynamics.evolves time initial final

def UniformForecastAt (dynamics : Dynamics State Time)
    (compatible : Information → State → Prop) (acceptable : State → State → Prop)
    (information : Information) (time : Time) (forecast : State) : Prop :=
  (∃ final, PossibleOutcomeAt dynamics compatible information time final) ∧
    ∀ final, PossibleOutcomeAt dynamics compatible information time final →
      acceptable forecast final

def HasUniformForecastAt (dynamics : Dynamics State Time)
    (compatible : Information → State → Prop) (acceptable : State → State → Prop)
    (information : Information) (time : Time) : Prop :=
  ∃ forecast, UniformForecastAt dynamics compatible acceptable information time forecast

theorem a_uniform_forecast_accepts_each_compatible_evolution
    (dynamics : Dynamics State Time) (compatible : Information → State → Prop)
    (acceptable : State → State → Prop) (information : Information)
    (time : Time) (forecast initial final : State)
    (prediction : UniformForecastAt dynamics compatible acceptable information time forecast)
    (consistent : compatible information initial) (evolution : dynamics.evolves time initial final) :
    acceptable forecast final :=
  prediction.2 final ⟨initial, consistent, evolution⟩

theorem incompatible_possible_outcomes_exclude_uniform_forecasting
    (dynamics : Dynamics State Time) (compatible : Information → State → Prop)
    (acceptable : State → State → Prop) (information : Information)
    (time : Time) (first second : State)
    (firstPossible : PossibleOutcomeAt dynamics compatible information time first)
    (secondPossible : PossibleOutcomeAt dynamics compatible information time second)
    (noCommon : ∀ forecast, ¬(acceptable forecast first ∧ acceptable forecast second)) :
    ¬HasUniformForecastAt dynamics compatible acceptable information time := by
  rintro ⟨forecast, _exists, prediction⟩
  exact noCommon forecast ⟨prediction first firstPossible, prediction second secondPossible⟩

theorem exact_initial_information_and_unique_evolution_admit_an_exact_forecast
    (dynamics : Dynamics State Time) (compatible : Information → State → Prop)
    (information : Information) (time : Time) (initial : State)
    (exactInformation : ∀ candidate, compatible information candidate ↔ candidate = initial)
    (unique : dynamics.UniqueForwardEvolutionAt time initial) :
    HasUniformForecastAt dynamics compatible Eq information time := by
  obtain ⟨final, evolution, uniqueness⟩ := unique
  refine ⟨final, ⟨final, initial, (exactInformation initial).mpr rfl, evolution⟩, ?_⟩
  rintro candidate ⟨start, consistent, candidateEvolution⟩
  have same := (exactInformation start).mp consistent
  subst start
  exact (uniqueness candidate candidateEvolution).symm

theorem no_compatible_evolution_excludes_a_uniform_forecast
    (dynamics : Dynamics State Time) (compatible : Information → State → Prop)
    (acceptable : State → State → Prop) (information : Information) (time : Time)
    (absent : ¬∃ initial final, compatible information initial ∧ dynamics.evolves time initial final) :
    ¬HasUniformForecastAt dynamics compatible acceptable information time := by
  rintro ⟨_forecast, ⟨final, initial, consistent, evolution⟩, _prediction⟩
  exact absent ⟨initial, final, consistent, evolution⟩

end FiniteInformation

/-!
## Determinism of an observed history

Hamilton 1834, p. 250, distinguishes coordinates from complete initial data;
Mori 1965, pp. 437-438, distinguishes a selected collective description and
its time scale from full microscopic evolution. These definitions isolate
exact, pointwise sufficiency of the observed state. They do not identify it
with Mori's most-probable-path interpretation or a statistical Markov law.

Each transition uses one and the same admitted history at both endpoints.
Different histories may agree now and disagree later. Time order and physical
scope belong to `allowed`; existence is not inferred from uniqueness.
-/

namespace ObservedHistory

universe w
variable {History : Type w} {State : Type u} {Time : Type v}

def dynamics (observe : Time → History → State)
    (allowed : Time → Time → History → Prop) (current : Time) : Dynamics State Time where
  evolves := fun future initial final =>
    ∃ history, allowed current future history ∧
      observe current history = initial ∧ observe future history = final

def FutureDeterminedAt (observe : Time → History → State)
    (allowed : Time → Time → History → Prop) (current future : Time) : Prop :=
  ∀ first second, allowed current future first → allowed current future second →
    observe current first = observe current second →
      observe future first = observe future second

theorem an_admitted_history_supplies_an_observed_evolution
    (observe : Time → History → State) (allowed : Time → Time → History → Prop)
    (current future : Time) (history : History) (admitted : allowed current future history) :
    (dynamics observe allowed current).evolves future
      (observe current history) (observe future history) :=
  ⟨history, admitted, rfl, rfl⟩

theorem determined_future_iff_observed_forward_uniqueness
    (observe : Time → History → State) (allowed : Time → Time → History → Prop)
    (current future : Time) :
    FutureDeterminedAt observe allowed current future ↔
      ∀ initial, (dynamics observe allowed current).ForwardDeterministicAt future initial := by
  constructor
  · intro determined initial first second firstEvolution secondEvolution
    obtain ⟨firstHistory, firstAllowed, firstCurrent, firstFuture⟩ := firstEvolution
    obtain ⟨secondHistory, secondAllowed, secondCurrent, secondFuture⟩ := secondEvolution
    exact firstFuture.symm.trans ((determined firstHistory secondHistory firstAllowed secondAllowed
      (firstCurrent.trans secondCurrent.symm)).trans secondFuture)
  · intro unique first second firstAllowed secondAllowed same
    exact unique (observe current first) (observe future first) (observe future second)
      ⟨first, firstAllowed, rfl, rfl⟩ ⟨second, secondAllowed, same.symm, rfl⟩

theorem determination_and_an_admitted_history_give_unique_observed_evolution
    (observe : Time → History → State) (allowed : Time → Time → History → Prop)
    (current future : Time) (history : History) (admitted : allowed current future history)
    (determined : FutureDeterminedAt observe allowed current future) :
    (dynamics observe allowed current).UniqueForwardEvolutionAt future (observe current history) :=
  forward_existence_and_determinism_at_establish_unique_evolution_at
    (dynamics observe allowed current) future (observe current history)
    ⟨observe future history,
      an_admitted_history_supplies_an_observed_evolution observe allowed current future history admitted⟩
    ((determined_future_iff_observed_forward_uniqueness observe allowed current future).mp
      determined (observe current history))

theorem equal_present_and_distinct_futures_give_observed_branching
    (observe : Time → History → State) (allowed : Time → Time → History → Prop)
    (current future : Time) (first second : History)
    (firstAllowed : allowed current future first) (secondAllowed : allowed current future second)
    (same : observe current first = observe current second)
    (different : observe future first ≠ observe future second) :
    (dynamics observe allowed current).ForwardBranchingAt future (observe current first) :=
  ⟨observe future first, observe future second,
    ⟨first, firstAllowed, rfl, rfl⟩, ⟨second, secondAllowed, same.symm, rfl⟩, different⟩

theorem determination_restricts_to_admitted_histories
    (observe : Time → History → State)
    (allowed restricted : Time → Time → History → Prop) (current future : Time)
    (within : ∀ history, restricted current future history → allowed current future history)
    (determined : FutureDeterminedAt observe allowed current future) :
    FutureDeterminedAt observe restricted current future :=
  fun first second firstAllowed secondAllowed =>
    determined first second (within first firstAllowed) (within second secondAllowed)

theorem no_admitted_present_history_excludes_observed_evolution
    (observe : Time → History → State) (allowed : Time → Time → History → Prop)
    (current future : Time) (initial : State)
    (absent : ¬∃ history, allowed current future history ∧ observe current history = initial) :
    ¬(dynamics observe allowed current).HasForwardEvolutionAt future initial := by
  rintro ⟨final, history, admitted, present, _future⟩
  exact absent ⟨history, admitted, present⟩

end ObservedHistory

namespace Countermodels

inductive TestState where
  | selected
  | successor
  | alternative
  | control
deriving DecidableEq

inductive TestTime where
  | selected
  | control
deriving DecidableEq

def vacuouslyDeterministic : Dynamics TestState TestTime where
  evolves
    | .control, .control, .control => True
    | _, _, _ => False

theorem empty_selected_evolution_retains_deterministic_control :
    ¬vacuouslyDeterministic.evolves .selected .selected .successor ∧
      vacuouslyDeterministic.evolves .control .control .control ∧
      vacuouslyDeterministic.UniqueForwardEvolutionAt .control .control := by
  refine ⟨by simp [vacuouslyDeterministic], trivial,
    ⟨.control, trivial, ?_⟩⟩
  intro candidate evolution
  cases candidate <;>
    simp [vacuouslyDeterministic] at evolution ⊢

theorem forward_determinism_does_not_supply_forward_existence :
    vacuouslyDeterministic.ForwardDeterministic ∧
      ¬vacuouslyDeterministic.HasForwardEvolutionAt
        .selected .selected := by
  constructor
  · intro time initial first second firstEvolution secondEvolution
    cases time <;> cases initial <;> cases first <;> cases second <;>
      simp [vacuouslyDeterministic] at *
  · rintro ⟨final, evolution⟩
    cases final <;> simp [vacuouslyDeterministic] at evolution

def deterministicButUnpredictable :
    PredictiveAccess TestState TestTime where
  evolves
    | .selected, .selected, .successor => True
    | .control, .control, .control => True
    | _, _, _ => False
  successorPredictable
    | .control, .control => True
    | _, _ => False

theorem dynamical_roles_distinguish_time_state_successor_and_prediction :
    deterministicButUnpredictable.evolves
        .selected .selected .successor ∧
      ¬deterministicButUnpredictable.evolves
        .selected .selected .alternative ∧
      deterministicButUnpredictable.evolves
        .control .control .control ∧
      ¬deterministicButUnpredictable.evolves
        .control .selected .successor ∧
      ¬deterministicButUnpredictable.successorPredictable
        .selected .selected ∧
      deterministicButUnpredictable.successorPredictable
        .control .control := by
  simp [deterministicButUnpredictable]

theorem unique_forward_evolution_can_be_unpredictable :
    deterministicButUnpredictable.UniqueButUnpredictableAt
      .selected .selected := by
  constructor
  · exact
      ⟨.successor, trivial, fun candidate candidateEvolution => by
        cases candidate <;>
          simp [deterministicButUnpredictable] at candidateEvolution ⊢⟩
  · exact id

end Countermodels

end PhysicsLogic.Paradigm.Dynamics
