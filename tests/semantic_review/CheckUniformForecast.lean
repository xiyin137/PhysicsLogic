import PhysicsLogicConsumer.ClassicalDynamics

/- Independent statement contracts, not human semantic approval. -/
set_option autoImplicit false

open PhysicsLogic.Paradigm.Dynamics
open PhysicsLogic.Paradigm.Dynamics.FiniteInformation
open PhysicsLogicConsumer.ClassicalDynamics
open PhysicsLogicConsumer.ClassicalDynamics.ForecastFromIntervals

universe u v w

example {State : Type u} {Time : Type v} {Information : Type w}
    (d : Dynamics State Time) (compatible : Information → State → Prop)
    (information : Information) (time : Time) (final : State) :
    PossibleOutcomeAt d compatible information time final ↔
      ∃ initial, compatible information initial ∧ d.evolves time initial final := Iff.rfl

example {State : Type u} {Time : Type v} {Information : Type w}
    (d : Dynamics State Time) (compatible : Information → State → Prop)
    (acceptable : State → State → Prop) (information : Information)
    (time : Time) (forecast : State) :
    UniformForecastAt d compatible acceptable information time forecast ↔
      (∃ final initial, compatible information initial ∧ d.evolves time initial final) ∧
        ∀ final, (∃ initial, compatible information initial ∧ d.evolves time initial final) →
          acceptable forecast final := Iff.rfl

example {State : Type u} {Time : Type v} {Information : Type w}
    (d : Dynamics State Time) (compatible : Information → State → Prop)
    (acceptable : State → State → Prop) (information : Information) (time : Time) :
    HasUniformForecastAt d compatible acceptable information time ↔
      ∃ forecast,
        (∃ final initial, compatible information initial ∧ d.evolves time initial final) ∧
          ∀ final, (∃ initial, compatible information initial ∧ d.evolves time initial final) →
            acceptable forecast final := Iff.rfl

example :
    (dynamics 1).UniqueForwardEvolutionAt (Real.log 4) 0 ∧
      ¬HasUniformForecastAt (dynamics 1) compatible
        (fun forecast actual => dist forecast actual ≤ (1 / 2 : Real))
        (Set.Icc (-(1 / 4 : Real)) (1 / 4)) (Real.log 4) :=
  unique_evolution_can_exclude_every_uniform_half_unit_forecast

example :
    ¬reliable 1 0 (Real.log 4) (1 / 4) (1 / 2) (Set.Icc 0 (1 / 4)) ∧
      HasUniformForecastAt (dynamics 1) compatible
        (fun forecast actual => dist forecast actual ≤ (1 / 2 : Real))
        (Set.Icc 0 (1 / 4)) (Real.log 4) ∧
      dist (flow 1 (Real.log 4) 0) (flow 1 (Real.log 4) (1 / 4)) = 2 * (1 / 2 : Real) :=
  nominal_failure_does_not_exclude_another_accurate_forecast

example :
    ¬HasUniformForecastAt (dynamics 1) compatible
      (fun forecast actual => dist forecast actual ≤ (1 / 2 : Real))
      (∅ : Set Real) (Real.log 4) :=
  empty_information_does_not_count_as_a_successful_forecast

example : HasUniformForecastAt (dynamics 1) compatible Eq ({0} : Set Real) (Real.log 4) :=
  exact_initial_information_allows_an_exact_forecast

example : ∀ rate time : Real, Continuous (flow rate time) :=
  continuous_dependence_at_each_fixed_time
example : ∀ delta : Real, 0 < delta → ∃ time initial : Real,
    0 ≤ time ∧ |initial| < delta ∧ 1 < |flow 1 time initial - flow 1 time 0| :=
  no_initial_radius_controls_all_future_times
example : thresholdDynamics.TotalDeterministicEvolution ∧
    (∀ delta : Real, 0 < delta → ∃ initial : Real,
      dist initial 0 < delta ∧ dist (thresholdStep initial) (thresholdStep 0) = 1) ∧
    ¬ContinuousAt thresholdStep 0 :=
  unique_threshold_evolution_does_not_supply_continuous_dependence

#print axioms continuous_dependence_at_each_fixed_time
#print axioms no_initial_radius_controls_all_future_times
#print axioms unique_threshold_evolution_does_not_supply_continuous_dependence
